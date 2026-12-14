import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 65a:13. Rav Pappa explains why furnishing the bed alone need not suffice.
MODEL: Assume the only additional need considered is protection from rough cords. Treat the pair of mats as a package.
-/
namespace Talmud.BedCordShortfall
open Catalog

def test (v : Person) (b r m : Prop) := v=«rav-pappa» ∧ (b ∧ (r → m))

theorem criterion (b r m : Prop) :
    ¬test «rav-pappa» b r False ∧ test «rav-pappa» b r m ↔ b ∧ r ∧ m := by
  simp [test] at * <;> grind

theorem boundary (b r m : Prop) :
    (test «rav-pappa» b r m ∧ ¬test «rav-pappa» b True m) ↔ b ∧ ¬r ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.BedCordShortfall
