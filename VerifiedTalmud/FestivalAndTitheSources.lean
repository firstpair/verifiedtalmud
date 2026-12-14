import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 7b:9. Rav Yosef reconstructs Rabbi’s festival and tithe clauses using distinct tannaitic positions.
MODEL: Test a proposed source on agreement with the festival view of Rabbi Shimon and the animal-tithe view of Rabbi Meir. The first and second coordinates can draw on separate sources.
-/
namespace Talmud.FestivalAndTitheSources
open Catalog

def test (v w : Person) (f t : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabi» ∧ (f ∧ t)

theorem criterion (f t g h : Prop) (p : test «rav-yosef-b-chiyya» «rabi» f h) (q : ¬test «rav-yosef-b-chiyya» «rabi» f t) (r : ¬test «rav-yosef-b-chiyya» «rabi» g h) :
    ¬t ∧ ¬g ∧ ¬test «rav-yosef-b-chiyya» «rabi» g t := by
  simp [test,«rav-yosef-b-chiyya»,«rabi»] at * <;> grind

theorem boundary (f t g h : Prop) :
    test «rav-yosef-b-chiyya» «rabi» (f ∨ g) (t ∨ h) ∧ ¬test «rav-yosef-b-chiyya» «rabi» f t ∧ ¬test «rav-yosef-b-chiyya» «rabi» g h ↔ (test «rav-yosef-b-chiyya» «rabi» f h ∧ ¬g ∧ ¬t) ∨ (test «rav-yosef-b-chiyya» «rabi» g t ∧ ¬f ∧ ¬h) := by
  simp [test,«rav-yosef-b-chiyya»,«rabi»] at * <;> grind

end Talmud.FestivalAndTitheSources
