import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 58b:7-8. Rav Huna son of Rav Natan transmits an alternative formulation of Rava’s hill distinction.
MODEL: Limit the run for the stated rise to the quoted four or five cubits. Code estimate as zero, spanning one and ordinary measurement two.
-/
namespace Talmud.HillSurveyVersions
open Catalog

def test (v : Person) (r p : Nat) := (r=4 ∨ r=5) ∧ (v=«rava» ∧ r=p+3 ∨ v=«rav-huna-b-rav-natan» ∧ r=p+4)

theorem criterion (r p q : Nat) (h : test «rava» r p) (k : test «rav-huna-b-rav-natan» r q) :
    p=q+1 ∧ q≤1 := by
  simp [test,«rava»,«rav-huna-b-rav-natan»] at * <;> grind

theorem boundary (r s : Nat) :
    test «rava» r 1 ∧ test «rav-huna-b-rav-natan» s 1 ↔ r=4 ∧ s=5 := by
  simp [test,«rava»,«rav-huna-b-rav-natan»] at * <;> grind

end Talmud.HillSurveyVersions
