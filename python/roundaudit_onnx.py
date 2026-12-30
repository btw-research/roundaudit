"""Probe a three-byte dot product on the ONNX Runtime CPU provider.

For a trusted, valid, flat ONNX inference graph with embedded tensors,
screen adjacent products in HWC order for ordinary convolutions and
K order for matrix products. Actual kernel choices may differ. Only
an explicit --emit creates a new model file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import operator
import sys
from pathlib import Path

import numpy as np

try:
    import onnx
    from google.protobuf.message import DecodeError
    from onnx import TensorProto as T
    from onnx import numpy_helper as nt
except ImportError as exc:
    raise ImportError("Install RoundAudit with its [onnx] extra") from exc

KINDS = {"QLinearConv", "QLinearMatMul"}


def pairing(w):
    """One row per output. Return a worst-pair test for signed weights."""
    if w.dtype != np.int8 or w.ndim not in (2, 4):
        raise ValueError("expected signed 8-bit K×N or MC×H×W weights")
    flat = w.T if w.ndim == 2 else w.transpose(0, 2, 3, 1).reshape(len(w), -1)
    even_width = 2 * (flat.shape[1] // 2)
    # Opposite signs cannot exceed 255*128 in either direction.
    # Like signs attain both extrema at a corner.
    totals = flat[:, :even_width:2].astype(np.int16) + flat[:, 1:even_width:2]
    return np.abs(totals) >= 129


def external(tensor):
    return tensor.data_location == T.EXTERNAL or bool(tensor.external_data)


def outside_scope(attr):
    a = onnx.AttributeProto
    if attr.type in (a.GRAPH, a.GRAPHS, a.SPARSE_TENSOR, a.SPARSE_TENSORS):
        return True
    return (attr.HasField("t") and external(attr.t)) or any(
        external(t) for t in attr.tensors
    )


def analyze(model):
    graph = model.graph
    if (
        graph.sparse_initializer
        or graph.quantization_annotation
        or model.training_info
        or model.functions
        or any(external(i) for i in graph.initializer)
        or any(outside_scope(a) for n in graph.node for a in n.attribute)
    ):
        raise ValueError("requires a flat inference graph with embedded dense weights")
    ini = {v.name: v for v in graph.initializer}
    protected = {i.name for i in graph.input}
    details = []
    for j, node in enumerate(graph.node):
        if node.op_type not in KINDS:
            continue
        entry = {"index": j, "name": node.name, "op": node.op_type}
        details.append(entry)
        if (
            node.domain not in ("", "ai.onnx")
            or len(node.input) < 8
            or any(
                node.input[i] not in ini or node.input[i] in protected
                for i in (2, 3, 5, 7)
            )
        ):
            entry.update(status="unsupported", reason="domain or constant requirements")
            continue
        x, w, z, y = (ini[node.input[i]] for i in (2, 3, 5, 7))
        if x.data_type != T.UINT8 or y.data_type != T.UINT8:
            entry.update(
                status="unsupported", reason="expected U8 activation and result"
            )
            continue
        if w.data_type == z.data_type == T.UINT8:
            entry.update(status="already_unsigned")
            continue
        if (
            w.data_type != T.INT8
            or z.data_type != T.INT8
            or np.any(nt.to_array(z) != 0)
        ):
            entry.update(
                status="unsupported",
                reason="expected U8S8 with symmetric weights and U8 result",
            )
            continue
        a = nt.to_array(w)
        if (
            (node.op_type == "QLinearMatMul" and a.ndim != 2)
            or (node.op_type == "QLinearConv" and a.ndim != 4)
            or a.size == 0
        ):
            entry.update(status="unsupported", reason="weight layout")
            continue
        group = next((i.i for i in node.attribute if i.name == "group"), 1)
        if group > 1:
            if group == a.shape[0] and a.shape[1] == 1:
                entry.update(status="depthwise", channels=group)
            else:
                entry.update(status="unsupported", reason="grouped convolution")
            continue
        hazards = pairing(a)
        entry.update(
            status="exposed" if np.any(hazards) else "within_range",
            channels=len(hazards),
            pairs=int(hazards.sum()),
            affected_channels=int(np.count_nonzero(hazards.any(axis=1))),
        )
    return details


def recode(model, selection="exposed"):
    """Recode selected signed nodes, raising ValueError for an empty selection."""
    if selection not in ("exposed", "all", "first"):
        raise ValueError("unknown selection")
    info = analyze(model)
    if not info or any(d["status"] == "unsupported" for d in info):
        raise ValueError("no native nodes or incomplete analysis")
    chosen = [
        d["index"]
        for d in info
        if d["status"] == "exposed"
        or (selection != "exposed" and d["status"] in ("within_range", "depthwise"))
    ]
    if selection == "first":
        chosen = chosen[:1]
    if not chosen:
        raise ValueError(f"selection '{selection}' matched no signed nodes")
    out = onnx.ModelProto()
    out.CopyFrom(model)
    g = out.graph
    ini = {v.name: v for v in g.initializer}
    names = (
        set(ini)
        | {o for n in g.node for o in n.output}
        | {v.name for v in [*g.input, *g.output, *g.value_info]}
    )
    keep = {v.name for v in [*g.input, *g.output, *g.value_info]}
    mapping = {}
    for j in chosen:
        node = g.node[j]
        for i in (3, 5):
            key = node.input[i]
            if key not in mapping:
                name = key + "_roundaudit_u8"
                while name in names:
                    name += "_"
                names.add(name)
                a = nt.to_array(ini[key])
                b = (a.astype(np.int16) + 128).astype(np.uint8)
                g.initializer.append(nt.from_array(np.asarray(b), name=name))
                mapping[key] = name
            node.input[i] = mapping[key]
    keep.update(t for n in g.node for t in n.input)
    drop = mapping.keys() - keep
    for i in reversed(range(len(g.initializer))):
        if g.initializer[i].name in drop:
            del g.initializer[i]
    onnx.checker.check_model(out)
    return out, chosen


def triplet():
    """Two inputs with identical exact dot products. On a saturating
    two-product path the first answer is 128 and the second is 253.
    """
    h = onnx.helper
    values = [
        np.float32(1 / 256),
        np.uint8(0),
        np.full((3, 1), 127, np.int8),
        np.float32(1),
        np.int8(0),
        np.float32(1),
        np.uint8(0),
    ]
    params = [
        nt.from_array(np.asarray(a), name="p" + str(i)) for i, a in enumerate(values)
    ]
    node = h.make_node("QLinearMatMul", ["x", *[a.name for a in params]], ["y"])
    graph = h.make_graph(
        [node],
        "same_sum",
        [h.make_tensor_value_info("x", T.UINT8, [1, 3])],
        [h.make_tensor_value_info("y", T.UINT8, [1, 1])],
        params,
    )
    return h.make_model(graph, opset_imports=[h.make_opsetid("", 12)], ir_version=8)


def probe(first=None):
    """Compare x,y,z with x,z,y. Explicit inputs include the pair prediction."""
    try:
        import onnxruntime as ort
    except ImportError as e:
        raise ValueError("install the optional onnxruntime package for --probe") from e

    if first is None:
        u, v, w = 255, 255, 0
    else:
        try:
            u, v, w = map(operator.index, first)
        except (TypeError, ValueError) as exc:
            raise ValueError("expected three integer input bytes") from exc
        if not all(0 <= x <= 255 for x in (u, v, w)):
            raise ValueError("each input byte must be in 0..255")
    inputs = [[u, v, w], [u, w, v]]
    accumulator = 127 * (u + v + w)

    def code(n):
        # All these nonnegative multiples of 1/256 have exact binary representations.
        return min(255, round(n / 256))

    expected = [code(accumulator)] * 2
    paired = [code(min(32767, 127 * (x + y)) + 127 * z) for x, y, z in inputs]
    a = triplet()
    b, _ = recode(a)
    data = {
        "onnxruntime": ort.__version__,
        "provider": "CPUExecutionProvider",
        "inputs": inputs,
        "math_accumulator": accumulator,
        "expected": expected,
        "scope": "one 1x3 by 3x1 QLinearMatMul on this process",
    }
    if first is not None:
        data["paired_prediction"] = paired
    for key, model in (("native", a), ("unsigned", b)):
        so = ort.SessionOptions()
        so.intra_op_num_threads = so.inter_op_num_threads = 1
        run = ort.InferenceSession(
            model.SerializeToString(), so, providers=["CPUExecutionProvider"]
        )
        data[key] = [
            int(run.run(None, {"x": np.array([x], dtype=np.uint8)})[0].item())
            for x in inputs
        ]
    data["observed_pair_pattern"] = (
        paired != expected and data["native"] == paired and data["unsigned"] == expected
    )
    return data


def summarize(info):
    """Distinguish signed screens, U8U8 controls and untested kernels."""
    screened = sum(d["status"] in ("within_range", "exposed") for d in info)
    unsigned = sum(d["status"] == "already_unsigned" for d in info)
    skipped = len(info) - screened - unsigned
    return {
        "complete": bool(info) and skipped == 0,
        "screened": screened,
        "already_unsigned": unsigned,
        "skipped": skipped,
        "exposed": sum(d["status"] == "exposed" for d in info),
        "nodes": info,
        "scope": "explicit QLinearConv and QLinearMatMul only, HWC/K adjacent pairs, no inferred fusions",
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("model", type=Path, nargs="?")
    src.add_argument(
        "--probe",
        action="store_true",
        help="run a built-in three-byte test using the installed ONNX Runtime CPU provider",
    )
    p.add_argument(
        "--input", nargs=3, type=int, metavar=("U", "V", "W"),
        help="with --probe, compare [U,V,W] to [U,W,V] and show the pair prediction",
    )
    p.add_argument(
        "--emit", type=Path, help="create a control only if at least one node changes"
    )
    p.add_argument(
        "--selection", choices=["exposed", "all", "first"], default="exposed"
    )
    p.add_argument(
        "--require-clear",
        action="store_true",
        help="exit 1 for a probe mismatch or exposed pair, 2 for incomplete model scope",
    )
    a = p.parse_args()
    try:
        if a.probe:
            if a.emit or a.selection != "exposed":
                p.error("choose a model to use --emit or --selection")
            data = probe(a.input)
            print(json.dumps(data, indent=2))
            return int(
                a.require_clear
                and (
                    data["native"] != data["expected"]
                    or data["unsigned"] != data["expected"]
                )
            )
        if a.input is not None:
            p.error("--input requires --probe")
        if a.selection != "exposed" and not a.emit:
            p.error("--selection requires --emit")
        source = a.model.read_bytes()
        m = onnx.load_model_from_string(source)
        info = analyze(m)
        result = summarize(info)
        result["source_sha256"] = hashlib.sha256(source).hexdigest()
        if a.emit:
            out, chosen = recode(m, a.selection)
            buf = out.SerializeToString()
            with a.emit.open("xb") as f:
                f.write(buf)
            result.update(
                edited_nodes=chosen, output_sha256=hashlib.sha256(buf).hexdigest()
            )
        print(json.dumps(result, indent=2))
        if not info or any(d["status"] == "unsupported" for d in info):
            return 2
        if a.require_clear and not result["complete"]:
            return 2
        return int(a.require_clear and result["exposed"] > 0)
    except (OSError, ValueError, DecodeError, onnx.checker.ValidationError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    sys.exit(main())
