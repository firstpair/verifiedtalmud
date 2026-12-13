import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 142b:12-13. Rav limits the coin case to forgetting and Rabbi Yohanan distinguishes use of the cushion from need for the space.
MODEL: Apply both restrictions together conditionally. Let f be forgetting, s need for space rather than use, and c carrying with coins rather than shaking them off. Compare the two indicated procedures, not all possible conduct.
-/
namespace Talmud.CushionPurposeInteraction
open Catalog

def test (v w : Person) (f s c : Prop) := v=«rav» ∧ w=«rabbi-yochanan-b-napacha» ∧ (f ∧ (s ↔ c))

theorem criterion (f s : Prop) :
    (test «rav» «rabbi-yochanan-b-napacha» f s True ∨ test «rav» «rabbi-yochanan-b-napacha» f s False) ↔ f := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (f s c : Prop) (h : test «rav» «rabbi-yochanan-b-napacha» f s c) :
    test «rav» «rabbi-yochanan-b-napacha» f (¬s) (¬c) ∧ ¬test «rav» «rabbi-yochanan-b-napacha» f (¬s) c := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CushionPurposeInteraction
