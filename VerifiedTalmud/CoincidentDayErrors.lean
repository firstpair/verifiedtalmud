import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 101b:4. Rabbi Yohanan reports the reversed attribution to Rabbi Yose the Galilean for coinciding Sabbath and Atonement.
MODEL: Restrict to exactly one mistaken awareness. Let s and y mark errors about Sabbath and Atonement respectively and l the offering liability.
-/
namespace Talmud.CoincidentDayErrors
open Catalog

def test (v w : Person) (s y l : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-yose-hagelili» ∧ (¬(s ↔ y) ∧ (s → l) ∧ (y → ¬l))

theorem criterion (s y l : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» s y l) :
    test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» y s (¬l) ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» y s l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (s y l : Prop) (q : test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» s y l) :
    (l ↔ s) ∧ ¬test «rabbi-yochanan-b-napacha» «rabbi-yose-hagelili» s (¬y) l := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.CoincidentDayErrors
