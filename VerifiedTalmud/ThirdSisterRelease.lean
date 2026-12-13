import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:1:9. After the first two sisters each undergo ḥalitza with a different brother, Rav allows either brother for the third. Shmuel requires both.
MODEL: Track minimal sufficiency for the third sister as a choice of available brothers. More availability never requires repeating an act under Rav.
-/
namespace Talmud.ThirdSisterRelease
open Catalog

def test (v : Person) (left right : Prop) := v=«rav» ∧ (left ∨ right) ∨ v=«shmuel-(amora)» ∧ left ∧ right

theorem criterion (l r : Prop) :
    test «rav» l r ∧ ¬test «shmuel-(amora)» l r ↔ (l ↔ ¬r) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (l r : Prop) :
    test «rav» l False ∧ test «rav» False r ↔ test «shmuel-(amora)» l r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.ThirdSisterRelease
