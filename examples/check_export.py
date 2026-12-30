"""Decide which signed nodes in a trusted ONNX export need a CPU comparison."""

import numpy as np
import onnx
from onnx import numpy_helper

import roundaudit_onnx as audit


def comparison_for(model):
    """Return an optional control and the original node indices to compare."""
    report = audit.summarize(audit.analyze(model))
    if not report["complete"] or not report["screened"]:
        raise ValueError("Need complete coverage and a signed target")
    if not report["exposed"]:
        return None, []
    return audit.recode(model)


def example(second_weight):
    model = audit.triplet()
    name = model.graph.node[0].input[3]
    weights = next(t for t in model.graph.initializer if t.name == name)
    pair_and_tail = np.array([[64], [second_weight], [0]], dtype=np.int8)
    weights.CopyFrom(numpy_helper.from_array(pair_and_tail, name=name))
    onnx.checker.check_model(model)
    return model


if __name__ == "__main__":
    for second in (64, 65):
        original = example(second)
        before = original.SerializeToString()
        control, indices = comparison_for(original)
        print(f"(64, {second}) -> compare nodes {indices}")
        assert original.SerializeToString() == before
        if second == 64:
            assert control is None and indices == []
        else:
            assert indices == [0]
            assert audit.analyze(control)[0]["status"] == "already_unsigned"
            try:
                comparison_for(control)
            except ValueError as exc:
                print(f"Unsigned control declined: {exc}")
            else:
                raise AssertionError("No signed weights were screened")
