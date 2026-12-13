import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 2b:1-4. Rabbah and Rav Yosef differ on removing an offering that ascended after an initial location defect.
MODEL: Model retention for Rabbi Shimon versus Rabbi Judah in the questioned case, alongside the comparison with an otherwise proper beginning followed by a placement defect under Rabbi Shimon. Exclude that comparison under Judah from the domain.
-/
namespace Talmud.AltarDefectStage
open Catalog

def test (v : Person) (s i : Prop) := s ∧ (v=«rav-yosef-b-chiyya» ∨ v=«rabbah-b-nachmani» ∧ ¬i)

theorem criterion (s i : Prop) :
    test «rav-yosef-b-chiyya» s i ∧ ¬test «rabbah-b-nachmani» s i ↔ s ∧ i := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (s : Prop) :
    (test «rav-yosef-b-chiyya» s True ↔ test «rav-yosef-b-chiyya» s False) ∧ ((test «rabbah-b-nachmani» s True ↔ test «rabbah-b-nachmani» s False) ↔ ¬s) := by
  simp [test,«rabbah-b-nachmani»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.AltarDefectStage
