import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 47a:3. Rav Yosef recommends Rabbi Yohanan through the precedent of sitting outside in the alternative report.
MODEL: Compare that recommendation with the concluding rule. The flag f selects the final ruling, s sitting inside, and b blessing over residence. Keep the blessing of time separate.
-/
namespace Talmud.EighthDayOutsidePrecedent
open Catalog

def test (v w : Person) (f s b : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬b ∧ (s ↔ f))

theorem criterion (s b : Prop) :
    (test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» True s b ∨ test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» False s b) ↔ ¬b := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f s b : Prop) (h : test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» f s b) :
    test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» (¬f) (¬s) b ∧ ¬test «rav-yosef-b-chiyya» «rabbi-yochanan-b-napacha» (¬f) s b := by
  simp [test,«rav-yosef-b-chiyya»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.EighthDayOutsidePrecedent
