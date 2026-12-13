import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 60b:7-8. The communal object moves from Rabbah to Rav Yosef and then Abaye, challenging an honor rationale for retaining the eruv house.
MODEL: Test an unconditional no-transfer inference on these successive custodians without identifying the object beyond the report.
-/
namespace Talmud.ShofarCustodyTransfer
open Catalog

def test (v w : Person) := v=«rabbah-b-nachmani» ∧ w=«rav-yosef-b-chiyya» ∨ v=«rav-yosef-b-chiyya» ∧ w=«abaye»

theorem criterion (v : Person) (h : test «rabbah-b-nachmani» v) (_k : test v «abaye») :
    v=«rav-yosef-b-chiyya» ∧ v≠«rabbah-b-nachmani» ∧ v≠«abaye» := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

theorem boundary (v w : Person) (h : test v w) :
    v≠w ∧ ¬test w v := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»,«abaye»] at * <;> grind

end Talmud.ShofarCustodyTransfer
