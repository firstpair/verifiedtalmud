import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 114b:3-5. Rav Yosef rejects an override merely to announce permission. Rav Sheisha son of Rav Idi distinguishes immediate permission. The Gemara adduces the silent transition to a festival.
MODEL: Compare predictions for an announcement whose only purpose would be to communicate permission. Treat the lack of a blast as negative evidence as in the objection.
-/
namespace Talmud.ImmediateFestivalSignal
open Catalog

def test (v : Person) (immediate blast : Prop) := (v=«rav-yosef-b-chiyya» ∧ ¬blast) ∨ (v=«rav-shesha-b-rav-idi» ∧ (immediate ↔ blast))

theorem criterion (i b : Prop) :
    (test «rav-yosef-b-chiyya» i b ↔ test «rav-shesha-b-rav-idi» i b) ↔ ¬i := by
  simp [test,«rav-yosef-b-chiyya»,«rav-shesha-b-rav-idi»] at * <;> grind

theorem boundary (i b : Prop) :
    test «rav-yosef-b-chiyya» i b ∧ ¬test «rav-shesha-b-rav-idi» i b ↔ i ∧ ¬b := by
  simp [test,«rav-yosef-b-chiyya»,«rav-shesha-b-rav-idi»] at * <;> grind

end Talmud.ImmediateFestivalSignal
