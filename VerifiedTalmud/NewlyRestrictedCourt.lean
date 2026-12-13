import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 7b:6-7. Rabbi Yoḥanan reads the new courtyard in the verse about Jehoshaphat as a new enactment, distinguishing Torah law.
MODEL: The king identifies the cited narrative. Test the source level of this single restriction only.
-/
namespace Talmud.NewlyRestrictedCourt
open Catalog

def test (v : Person) (king : Person) (torah enactment : Prop) := v=«rabbi-yochanan-b-napacha» ∧ king=«yehoshafat» ∧ ¬torah ∧ enactment

theorem separate (t e : Prop) (h : test «rabbi-yochanan-b-napacha» «yehoshafat» t e) :
    (t ∨ e) ∧ ¬((t ∨ e) → t) := by
  simp [test,«rabbi-yochanan-b-napacha»,«yehoshafat»] at * <;> grind

theorem loss (t e : Prop) :
    test «rabbi-yochanan-b-napacha» «yehoshafat» t e ↔ ((t ∨ e) ∧ ¬t) := by
  simp [test,«rabbi-yochanan-b-napacha»,«yehoshafat»] at * <;> grind

end Talmud.NewlyRestrictedCourt
