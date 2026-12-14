import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 75b:5-7. Rava’s first argument from silence about later generations faces a legal alternative explanation.
MODEL: Distinguish the initial reading from a restriction confined to the individual. Test the subsequent analogy as an independent way of requiring that reading.
-/
namespace Talmud.GenerationalSilenceInference
open Catalog

def test (v : Person) (p l a : Prop) := v=«rava» ∧ ((p ∨ l) ∧ (a → p))

theorem criterion (l a : Prop) :
    test «rava» True l a ∧ test «rava» False l a ↔ l ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (l a : Prop) :
    ¬test «rava» False l a ∧ test «rava» False l False ↔ a ∧ l := by
  simp [test] at * <;> grind

end Talmud.GenerationalSilenceInference
