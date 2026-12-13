import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:2:5. Rabbi Zeira reports two formation periods. The Hebrew names seven and nine, with sharply different inferences at eight.
MODEL: Model only the historical argument for births at seven through nine, taking survival at term as given. No medical claim.
-/
namespace Talmud.FormationAlternatives
open Catalog

def test (v : Person) (term born : Nat) := v=«rav-zera» ∧ (term=7 ∨ term=9) ∧ term≤born

theorem identity (t b : Nat) (h : b<9) :
    test «rav-zera» t b ↔ t=7 ∧ 7≤b := by
  simp [test] at * <;> omega

theorem split (b : Nat) :
    (test «rav-zera» 7 b ∧ ¬test «rav-zera» 9 b) ↔ b=7 ∨ b=8 := by
  simp [test] at * <;> omega

end Talmud.FormationAlternatives
