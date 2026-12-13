import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 57b:5-7. Rabbi Yoshiah and Rabbi Yonatan differ on which measuring surfaces were anointed.
MODEL: Cross liquid versus dry measures with inner versus outer surfaces.
-/
namespace Talmud.MeasureAnointingMatrix
open Catalog

def test (v : Person) (l i : Prop) := v=«rabbi-yoshiah» ∧ (l ∨ i) ∨ v=«rabbi-yonatan» ∧ l ∧ i

theorem criterion (l i : Prop) :
    test «rabbi-yoshiah» l i ∧ ¬test «rabbi-yonatan» l i ↔ (l ↔ ¬i) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

theorem boundary (l i : Prop) :
    test «rabbi-yoshiah» l i ↔ ¬test «rabbi-yonatan» (¬l) (¬i) := by
  simp [test,«rabbi-yoshiah»,«rabbi-yonatan»] at * <;> grind

end Talmud.MeasureAnointingMatrix
