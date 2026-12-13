import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 113a:13. The objection to Rav Sheshet’s one-piece practice notes that transfer could also occur between sides of one piece.
MODEL: Compare possible transfer paths only, not a factual account of absorption.
-/
namespace Talmud.PieceArgument
open Catalog

def test (v : Person) (_cross internal : Prop) := v=«rav-sheshet» ∧ internal

theorem effective (c i : Prop) :
    ((c ∨ i) ∧ ¬test «rav-sheshet» c i) ↔ c ∧ ¬i := by
  simp [test] at * <;> grind

theorem persistence (c i : Prop) (h : i) :
    test «rav-sheshet» c i ∧ test «rav-sheshet» (¬c) i := by
  simp [test] at * <;> grind

end Talmud.PieceArgument
