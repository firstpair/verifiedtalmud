import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 146b:2. Rav Hisda and Rava differ on how low a former opening may be while still serving the filtering function.
MODEL: Use integer levels from the bottom, with sediment below the wine surface. Omit exact boundary heights from the comparison.
-/
namespace Talmud.BarrelSealHeight
open Catalog

def test (v : Person) (s w x : Nat) := s<w ∧ x≠s ∧ x≠w ∧ (v=«rav-chisda» ∧ w<x ∨ v=«rava» ∧ s<x)

theorem criterion (s w x : Nat) :
    test «rava» s w x ∧ ¬test «rav-chisda» s w x ↔ s<x ∧ x<w := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

theorem boundary (s w x y : Nat) (h : test «rava» s w x) (q : ¬test «rav-chisda» s w x) (k : test «rav-chisda» s w y) :
    x<y ∧ x+2≤y ∧ s+2≤w := by
  simp [test,«rav-chisda»,«rava»] at * <;> grind

end Talmud.BarrelSealHeight
