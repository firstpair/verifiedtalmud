import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 4:1:5. The banker transaction at eight denars is treated as two sales requiring separate acts of acquisition.
MODEL: Fix the reported arrangement, with pulling by each recipient the only contemplated means of acquisition. The earlier exchange dispute is left open because the names vary.
-/
namespace Talmud.IndependentAnimalTransfers
open Catalog

def test (c d x y : Prop) := (c ↔ x) ∧ (d ↔ y)

theorem criterion (c d x y : Prop) (h : test c d x y) :
    ((x ∨ y) ∧ ¬(x ∧ y)) ↔ (c ↔ ¬d) := by
  simp [test] at * <;> grind

theorem boundary (c d x y : Prop) (h : test c d x y) :
    test d c x y ↔ (x ↔ y) := by
  simp [test] at * <;> grind

end Talmud.IndependentAnimalTransfers
