import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:5:2. Rabbi Jonah distinguishes intentional labor from drawing under a yoke even unintentionally.
MODEL: Test disqualification by these two grounds only.
-/
namespace Talmud.YokeIntent
open Catalog

def test (v : Person) (w y i : Prop) := v=«rabbi-yonah» ∧ (y ∨ w ∧ i)

theorem criterion (w y : Prop) :
    test «rabbi-yonah» w y True ∧ ¬test «rabbi-yonah» w y False ↔ w ∧ ¬y := by
  simp [test] at * <;> grind

theorem boundary (w y : Prop) :
    test «rabbi-yonah» w y True ∧ test «rabbi-yonah» w y False ↔ y := by
  simp [test] at * <;> grind

end Talmud.YokeIntent
