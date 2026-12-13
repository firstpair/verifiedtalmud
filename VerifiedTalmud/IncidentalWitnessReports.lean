import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 121b:15. Rav Yosef relies on incidental statements of death rather than purposeful testimony in the two examples.
MODEL: Hold reliability conditions outside this discussion fixed. Track support from either of two independent reports with the same incidental character test. This combines examples analytically, not historically.
-/
namespace Talmud.IncidentalWitnessReports
open Catalog

def test (v : Person) (d i : Prop) := v=«rav-yosef-b-chiyya» ∧ (d ∧ ¬i)

theorem criterion (a b i j : Prop) :
    (test «rav-yosef-b-chiyya» a i ∨ test «rav-yosef-b-chiyya» b j) ∧ ¬test «rav-yosef-b-chiyya» a i ↔ b ∧ ¬j ∧ (¬a ∨ i) := by
  simp [test] at * <;> grind

theorem boundary (a b i j : Prop) :
    (test «rav-yosef-b-chiyya» a i ∨ test «rav-yosef-b-chiyya» b j) ∧ (test «rav-yosef-b-chiyya» a (¬i) ∨ test «rav-yosef-b-chiyya» b (¬j)) ↔ a ∧ b ∧ ¬(i ↔ j) := by
  simp [test] at * <;> grind

end Talmud.IncidentalWitnessReports
