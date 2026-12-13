import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 61b:12-13. Rav Pappa and Rav Nahman bar Yitzhak give derivations for the intermediate stage in the High Priest passage.
MODEL: Compare two exclusions with a positive characterization of the intervening stage. Model ordered stage boundaries only, without assigning calendar ages.
-/
namespace Talmud.IntermediateStageReading
open Catalog

def test (v : Person) (a b x : Nat) := (v=«rav-pappa» ∧ ¬x<a ∧ ¬b≤x) ∨ (v=«rav-nahman-b-yitzhak» ∧ a≤x ∧ x-a<b-a)

theorem criterion (a b x : Nat) :
    test «rav-pappa» a b x ↔ test «rav-nahman-b-yitzhak» a b x := by
  simp [test,«rav-pappa»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (a b : Nat) :
    (∃ x : Nat, test «rav-pappa» a b x ∧ test «rav-nahman-b-yitzhak» a b x) ↔ a<b := by
  simp [test,«rav-pappa»,«rav-nahman-b-yitzhak»] <;> constructor
  · rintro ⟨x,h⟩
    omega
  · intro h
    exact ⟨a,by omega⟩

end Talmud.IntermediateStageReading
