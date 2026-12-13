import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 38b:9. Eleazar contrasts Obadiah among two wicked neighbors with Esau among two righteous neighbors.
MODEL: Test the proposed rule that the central person necessarily resembles two like neighbors. Use only the moral contrasts of this homily.
-/
namespace Talmud.NeighborInfluenceCases
open Catalog

def test (v : Person) (center neighbors : Prop) := v=«obadiah» ∧ center ∧ ¬neighbors ∨ v=«esau» ∧ ¬center ∧ neighbors

theorem criterion (c n : Prop) :
    (test «obadiah» c n ∨ test «esau» c n) ↔ ¬(c ↔ n) := by
  simp [test,«obadiah»,«esau»] at * <;> grind

theorem boundary (c n : Prop) :
    test «obadiah» c n ↔ test «esau» n c := by
  simp [test,«obadiah»,«esau»] at * <;> grind

end Talmud.NeighborInfluenceCases
