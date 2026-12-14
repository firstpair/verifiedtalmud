import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Moed Katan 2:3:5. Rabbi Yohanan lists a mitzvah gathering and sanctification of the month as grounds for borrowing.
MODEL: Treat only coverage by the two named purposes. Neither an exclusive list nor a practical financing ruling is implied.
-/
namespace Talmud.CommunalBorrowingGrounds
open Catalog

def test (v : Person) (g m : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((g ∨ m))

theorem criterion (g m : Prop) :
    test «rabbi-yochanan-b-napacha» g m ∧ ¬test «rabbi-yochanan-b-napacha» g False ↔ m ∧ ¬g := by
  simp [test] at * <;> grind

theorem boundary (g m : Prop) :
    test «rabbi-yochanan-b-napacha» g m ∧ test «rabbi-yochanan-b-napacha» (¬g) (¬m) ↔ ¬(g ↔ m) := by
  simp [test] at * <;> grind

end Talmud.CommunalBorrowingGrounds
