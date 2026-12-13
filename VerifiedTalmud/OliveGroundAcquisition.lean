import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Gittin 5:9:8. Rabbi Yose calls taking the fallen olives outright robbery. Hand acquisition removes the distinction.
MODEL: Compare full ownership grounds only, leaving the prohibition for peace intact.
-/
namespace Talmud.OliveGroundAcquisition
open Catalog

def test (v : Person) (g h y : Prop) := v=«rabbi-yose-b-chalafta» ∧ (h ∨ (g ∧ y))

theorem criterion (g h : Prop) :
    test «rabbi-yose-b-chalafta» g h True ∧ ¬test «rabbi-yose-b-chalafta» g h False ↔ g ∧ ¬h := by
  simp [test] at * <;> grind

theorem boundary (g h : Prop) :
    test «rabbi-yose-b-chalafta» g h True ∧ test «rabbi-yose-b-chalafta» g h False ↔ h := by
  simp [test] at * <;> grind

end Talmud.OliveGroundAcquisition
