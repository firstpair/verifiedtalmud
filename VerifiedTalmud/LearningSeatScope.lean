import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:5:16. Rabbi Yohanan cites priority of learning over inherited rank. The ensuing discussion extends the scope to seating.
MODEL: Fix the stated disparity in rank and test whether overriding it for relief also governs seating. The extension is not assigned to Rabbi Yohanan.
-/
namespace Talmud.LearningSeatScope
open Catalog

def test (v : Person) (l e s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (l ∧ (¬s ∨ e))

theorem criterion (l e : Prop) :
    test «rabbi-yochanan-b-napacha» l e False ∧ ¬test «rabbi-yochanan-b-napacha» l e True ↔ l ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (l s : Prop) :
    test «rabbi-yochanan-b-napacha» l True s ∧ ¬test «rabbi-yochanan-b-napacha» l False s ↔ l ∧ s := by
  simp [test] at * <;> grind

end Talmud.LearningSeatScope
