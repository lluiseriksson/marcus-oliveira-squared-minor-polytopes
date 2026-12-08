import ast
from pathlib import Path
import sympy as sp

from scripts.verify_zero_float import (
    verify_tao_S6_and_Z2,
    verify_cyclotomic_rigidity_and_perms,
    verify_spin6_su4_projector,
    verify_M4_strict_separation,
    verify_universal_dft_measures,
)


def test_ast_zero_float_and_no_truediv():
    """Strict AST audit: ZERO float literals, ZERO float() calls, ZERO ast.Div (/) in verify_zero_float.py."""
    src_path = Path(__file__).resolve().parent.parent / "scripts" / "verify_zero_float.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal forbidden: {node.value} at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division (/) forbidden at line {node.lineno}; use sp.Rational")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call forbidden at line {node.lineno}")


def test_tao_S6_and_Z2():
    res = verify_tao_S6_and_Z2()
    assert res["z2_count"] == 45
    assert res["nonzero_count"] == 180
    assert res["nonzero_minor_sq"] == sp.Rational(1, 12)


def test_cyclotomic_rigidity_and_perm_spectrum():
    res = verify_cyclotomic_rigidity_and_perms()
    assert res["perm_counts"] == {1: 360, 5: 360}
    assert res["arrowhead_count"] == 36


def test_spin6_su4_projector_Pi10():
    res = verify_spin6_su4_projector()
    assert res["comm_pairs"] == 45
    assert res["Pi10_rank"] == 10
    assert res["F_Z2_I4"] == 5
    assert res["F_Z2_Wmin"] == 1


def test_M4_strict_separation():
    res = verify_M4_strict_separation()
    assert res["O4_gap"] == sp.Rational(14, 625)


def test_universal_dft_measures_H4_F4_F5_F6():
    res = verify_universal_dft_measures()
    assert res == {"H4_eqs": 52, "F4_eqs": 52, "F5_eqs": 125, "F6_eqs": 661}
