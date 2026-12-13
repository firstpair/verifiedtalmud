import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 97a:15-17. Rava reconciles the two granddaughter passages by distinguishing marriage from a relationship lacking that kinship.
MODEL: Test the prohibitions discussed only, taking d as direct descent and m as kinship through marriage to the ancestor. Let r select the proposed reversal rejected by the text.
-/
namespace Talmud.RavaKinshipScope
open Catalog

def test (v : Person) (r d m : Prop) := v=«rava» ∧ (d ∨ ((¬r ∧ m) ∨ (r ∧ ¬m)))

theorem criterion (d m : Prop) :
    (test «rava» False d m ↔ test «rava» True d m) ↔ d := by
  simp [test] at * <;> grind

theorem boundary (r d : Prop) :
    test «rava» r d True ∧ ¬test «rava» r d False ↔ ¬d ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.RavaKinshipScope
