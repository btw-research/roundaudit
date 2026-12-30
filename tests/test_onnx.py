import contextlib
import io
import json
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np


class TestOnnx(unittest.TestCase):
    def setUp(self):
        import roundaudit_onnx as api

        self.api = api

    def test_all_weight_pairs(self):
        a, b = np.meshgrid(
            np.arange(-128, 128, dtype=np.int32), np.arange(-128, 128, dtype=np.int32)
        )
        hazards = self.api.pairing(np.stack((a.ravel(), b.ravel())).astype(np.int8))
        corners = [u * a + v * b for u in (0, 255) for v in (0, 255)]
        expected = (np.minimum.reduce(corners) < -32768) | (
            np.maximum.reduce(corners) > 32767
        )
        np.testing.assert_array_equal(hazards.ravel(), expected.ravel())

    def example(self):
        import onnx
        from onnx import TensorProto as T
        from onnx import helper as h
        from onnx import numpy_helper as nt

        w = np.array([[127, 64], [127, 64], [0, 1]], np.int8)
        values = [
            np.float32(0.001),
            np.uint8(0),
            w,
            np.float32(1),
            np.int8(0),
            np.float32(1),
            np.uint8(0),
        ]
        params = [
            nt.from_array(np.asarray(a), name="var" + str(i))
            for i, a in enumerate(values)
        ]
        op = h.make_node("QLinearMatMul", ["x", *[t.name for t in params]], ["y"])
        graph = h.make_graph(
            [op],
            "example",
            [h.make_tensor_value_info("x", T.UINT8, [1, 3])],
            [h.make_tensor_value_info("y", T.UINT8, [1, 2])],
            params,
        )
        model = h.make_model(
            graph, opset_imports=[h.make_opsetid("", 12)], ir_version=8
        )
        onnx.checker.check_model(model)
        return model

    def convolution(self, weights, group=1):
        import onnx
        from onnx import helper as h
        from onnx import numpy_helper as nt

        model = self.example()
        graph = model.graph
        node = graph.node[0]
        node.op_type = "QLinearConv"
        node.attribute.append(h.make_attribute("group", group))
        graph.initializer[2].CopyFrom(nt.from_array(weights, name=node.input[3]))
        outputs, channels, height, width = weights.shape
        for tensor, dims in (
            (graph.input[0], [1, channels * group, height, width]),
            (graph.output[0], [1, outputs, 1, 1]),
        ):
            shape = tensor.type.tensor_type.shape
            del shape.dim[:]
            for d in dims:
                shape.dim.add().dim_value = d
        onnx.checker.check_model(model)
        return model

    def centered(self, model):
        from onnx import numpy_helper as nt

        values = {p.name: nt.to_array(p) for p in model.graph.initializer}
        op = model.graph.node[0]
        return values[op.input[3]].astype(int) - int(values[op.input[5]])

    def invoke(self, *args):
        stdout, stderr = io.StringIO(), io.StringIO()
        with (
            patch("sys.argv", ["roundaudit-onnx", *args]),
            contextlib.redirect_stdout(stdout),
            contextlib.redirect_stderr(stderr),
        ):
            try:
                code = self.api.main()
            except SystemExit as e:
                code = e.code
        return code, stdout.getvalue(), stderr.getvalue()

    def cli(self, buf, *args):
        with TemporaryDirectory() as td:
            src = Path(td) / "test.onnx"
            src.write_bytes(buf)
            result = self.invoke(str(src), *args)
            self.assertEqual(src.read_bytes(), buf)
            return result

    def test_probe(self):
        code, text, err = self.invoke("--probe", "--require-clear")
        self.assertEqual(err, "")
        result = json.loads(text)
        self.assertEqual(result["provider"], "CPUExecutionProvider")
        self.assertEqual(result["inputs"], [[255, 255, 0], [255, 0, 255]])
        self.assertEqual(result["math_accumulator"], 64770)
        self.assertEqual(result["expected"], [253, 253])
        for key in ("native", "unsigned"):
            self.assertEqual(len(result[key]), 2)
            self.assertTrue(all(0 <= x <= 255 for x in result[key]))
        self.assertEqual(
            result["observed_pair_pattern"],
            result["native"] == [128, 253] and result["unsigned"] == [253, 253],
        )
        self.assertEqual(
            code,
            int(any(result[k] != [253, 253] for k in ("native", "unsigned"))),
        )

    def test_changed_input(self):
        code, text, _ = self.invoke("--probe", "--input", "128", "128", "0")
        self.assertEqual(code, 0)
        result = json.loads(text)
        self.assertEqual(result["inputs"], [[128, 128, 0], [128, 0, 128]])
        self.assertEqual(result["math_accumulator"], 32512)
        self.assertEqual(result["expected"], [127, 127])
        self.assertEqual(result["paired_prediction"], [127, 127])
        self.assertFalse(result["observed_pair_pattern"])
        self.assertEqual(result["native"], [127, 127])
        self.assertEqual(result["unsigned"], [127, 127])

    def test_probe_bounds(self):
        for invalid in ("-1", "256", "1.5"):
            self.assertEqual(self.invoke("--probe", "--input", "0", "1", invalid)[0], 2)
        self.assertEqual(self.cli(b"", "--input", "1", "2", "3")[0], 2)

    def test_emit_exclusive(self):
        import onnx

        source = self.api.triplet().SerializeToString()
        with TemporaryDirectory() as td:
            target = Path(td) / "control.onnx"
            args = ("--emit", str(target))
            code, text, _ = self.cli(source, *args)
            self.assertEqual(code, 0)
            self.assertEqual(json.loads(text)["edited_nodes"], [0])
            buf = target.read_bytes()
            control = onnx.load_model_from_string(buf)
            self.assertEqual(self.api.analyze(control)[0]["status"], "already_unsigned")
            self.assertEqual(self.cli(source, *args)[0], 2)
            self.assertEqual(target.read_bytes(), buf)

    def test_emit_no_selected_nodes(self):
        safe = self.convolution(np.ones((1, 2, 1, 2), np.int8))
        depthwise = self.convolution(np.ones((2, 1, 1, 1), np.int8), group=2)
        unsigned, _ = self.api.recode(self.api.triplet())
        for status, model in (
            ("within_range", safe),
            ("depthwise", depthwise),
            ("already_unsigned", unsigned),
        ):
            with self.subTest(status=status), TemporaryDirectory() as td:
                self.assertEqual(self.api.analyze(model)[0]["status"], status)
                with self.assertRaisesRegex(ValueError, "matched no signed nodes"):
                    self.api.recode(model)
                target = Path(td) / "control.onnx"
                args = ("--emit", str(target))
                source = model.SerializeToString()
                code, text, err = self.cli(source, *args)
                self.assertEqual(code, 2)
                self.assertEqual(text, "")
                self.assertIn("matched no signed nodes", err)
                self.assertFalse(target.exists())
                code, text, _ = self.cli(source, *args, "--selection", "all")
                if status == "already_unsigned":
                    self.assertEqual(code, 2)
                    self.assertFalse(target.exists())
                else:
                    self.assertEqual(code, 0)
                    self.assertEqual(json.loads(text)["edited_nodes"], [0])
                    self.assertTrue(target.is_file())

    def test_convolution_hwc_pairing(self):
        weights = np.array([[[[127, 0]], [[127, 0]]]], np.int8)
        # Storage order pairs 127 with 0 twice. HWC pairs the two 127s.
        storage = self.api.pairing(weights.reshape(-1, 1))
        np.testing.assert_array_equal(storage, [[False, False]])
        np.testing.assert_array_equal(self.api.pairing(weights), [[True, False]])

        model = self.convolution(weights)
        (record,) = self.api.analyze(model)
        self.assertEqual(record["status"], "exposed")
        self.assertEqual(record["pairs"], 1)
        self.assertEqual(record["affected_channels"], 1)
        control, chosen = self.api.recode(model)
        self.assertEqual(chosen, [0])
        self.assertEqual(self.api.analyze(control)[0]["status"], "already_unsigned")
        np.testing.assert_array_equal(self.centered(model), weights)
        np.testing.assert_array_equal(self.centered(control), weights)

    def test_local_function_in_mixed_graph(self):
        import onnx
        from onnx import TensorProto as T
        from onnx import helper as h
        from onnx import numpy_helper as nt

        m = self.example()
        graph = m.graph
        formal = ["a", "as", "az", "b", "bs", "bz", "ys", "yz"]
        wrapped = h.make_function(
            "local",
            "Hidden",
            formal,
            ["out"],
            [h.make_node("QLinearMatMul", formal, ["out"])],
            opset_imports=[h.make_opsetid("", 12)],
        )
        m.functions.append(wrapped)
        m.opset_import.append(h.make_opsetid("local", 1))
        params = list(graph.node[0].input)
        graph.node.append(h.make_node("Hidden", params, ["z"], domain="local"))
        graph.output.append(h.make_tensor_value_info("z", T.UINT8, [1, 2]))
        graph.initializer.append(nt.from_array(np.ones((3, 2), np.int8), name="safe"))
        graph.node[0].input[3] = "safe"
        onnx.checker.check_model(m)
        code, _, err = self.cli(m.SerializeToString(), "--require-clear")
        self.assertEqual(code, 2)
        self.assertIn("flat inference", err)
        with self.assertRaises(ValueError):
            self.api.recode(m)

    def test_external_tensor_in_constant(self):
        from onnx import TensorProto as T
        from onnx import helper as h
        from onnx import numpy_helper as nt
        from onnx.external_data_helper import set_external_data

        m = self.example()
        t = nt.from_array(np.array([1], dtype=np.uint8), name="side")
        set_external_data(t, location="constant.bin")
        t.ClearField("raw_data")
        m.graph.node.append(h.make_node("Constant", [], ["v"], value=t))
        m.graph.output.append(h.make_tensor_value_info("v", T.UINT8, [1]))
        with self.assertRaisesRegex(ValueError, "embedded"):
            self.api.analyze(m)
        with self.assertRaisesRegex(ValueError, "embedded"):
            self.api.recode(m)

    def test_wrong_unsigned_activation_or_result(self):
        from onnx import TensorProto as T

        for j in (2, 7):
            model, _ = self.api.recode(self.example())
            name = model.graph.node[0].input[j]
            p = next(p for p in model.graph.initializer if p.name == name)
            p.data_type = T.INT8
            if j == 2:
                model.graph.input[0].type.tensor_type.elem_type = T.INT8
            else:
                model.graph.output[0].type.tensor_type.elem_type = T.INT8
            self.assertEqual(self.api.analyze(model)[0]["status"], "unsupported")

    def test_exits(self):
        m = self.example()
        self.assertEqual(self.cli(b"\xff", "--require-clear")[0], 2)
        code, text, _ = self.cli(m.SerializeToString(), "--require-clear")
        self.assertEqual(code, 1)
        self.assertEqual(json.loads(text)["screened"], 1)
        pair, _ = self.api.recode(m)
        self.assertEqual(self.cli(pair.SerializeToString(), "--require-clear")[0], 0)
        m = self.convolution(np.ones((2, 1, 1, 1), np.int8), group=2)
        code, text, _ = self.cli(m.SerializeToString(), "--require-clear")
        self.assertEqual(code, 2)
        report = json.loads(text)
        self.assertFalse(report["complete"])
        self.assertEqual(report["skipped"], 1)
        self.assertEqual(report["screened"], 0)
        self.assertEqual(self.cli(m.SerializeToString())[0], 0)

    def test_copy(self):
        m = self.example()
        original = m.SerializeToString()
        (record,) = self.api.analyze(m)
        self.assertEqual(record["affected_channels"], 1)
        clone, idx = self.api.recode(m)
        self.assertEqual(m.SerializeToString(), original)
        self.assertEqual(idx, [0])
        self.assertEqual(self.api.analyze(clone)[0]["status"], "already_unsigned")

        np.testing.assert_array_equal(self.centered(m), self.centered(clone))

    def test_shared_constant(self):
        from onnx import TensorProto as T
        from onnx import helper as h

        m = self.example()
        key = m.graph.node[0].input[3]
        m.graph.node.append(h.make_node("Identity", [key], ["unchanged"]))
        m.graph.output.append(h.make_tensor_value_info("unchanged", T.INT8, [3, 2]))
        out, _ = self.api.recode(m)
        self.assertIn(key, [p.name for p in out.graph.initializer])
        self.assertNotEqual(key, out.graph.node[0].input[3])

    def test_requirements(self):
        m = self.example()
        m.graph.node[0].input[3] = "x"
        self.assertEqual(self.api.analyze(m)[0]["status"], "unsupported")
        with self.assertRaises(ValueError):
            self.api.recode(m)


if __name__ == "__main__":
    unittest.main()
