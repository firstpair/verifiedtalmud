import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 6:1:8-9. Yehuda permits equal seating. Abbahu requires litigants to stand when testimony is received.
MODEL: Compare the general equality condition with the additional timing constraint, holding equal speaking opportunities fixed. No contradiction presumed outside testimony.
-/
namespace Talmud.EqualCourtPosture
open Catalog

def test (v : Person) (left right receiving : Prop) := (left ↔ right) ∧ (v=«rabbi-yehudah-b-ilai» ∨ v=«rabbi-abahu» ∧ (receiving → left ∧ right))

theorem criterion (l r s : Prop) :
    test «rabbi-yehudah-b-ilai» l r s ∧ ¬test «rabbi-abahu» l r s ↔ ¬l ∧ ¬r ∧ s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-abahu»] at * <;> grind

theorem boundary (l r : Prop) :
    test «rabbi-abahu» l r True ↔ l ∧ r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-abahu»] at * <;> grind

end Talmud.EqualCourtPosture
