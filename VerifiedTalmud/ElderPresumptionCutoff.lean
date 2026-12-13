import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 28a:7. Rava limits the presumption of life in the old-age case and distinguishes ordinary illness from the dying condition.
MODEL: Model parallel tests for the two classes separately. For an elder use completed years and interpret strength as eighty. For illness use a flag for dying. This is Rava’s proposal alone.
-/
namespace Talmud.ElderPresumptionCutoff
open Catalog

def test (v : Person) (e d : Prop) (x : Nat) := v=«rava» ∧ ((e ∧ x<80) ∨ (¬e ∧ ¬d))

theorem criterion (d : Prop) (x k : Nat) (_q : test «rava» True d x) :
    ¬test «rava» True d (x+k) ↔ 80-x≤k := by
  simp [test] at * <;> omega

theorem boundary (d : Prop) (x : Nat) :
    (test «rava» True d x ↔ test «rava» False d x) ↔ (d ↔ 80≤x) := by
  simp [test] at * <;> grind

end Talmud.ElderPresumptionCutoff
