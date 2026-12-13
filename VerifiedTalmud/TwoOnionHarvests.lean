import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:2:1-2. Rabbi Jeremiah explains separate obligations by moist onions sold and dry onions stored.
MODEL: Let positive obligations for both batches be assessed independently. Compare actual allocations with their pooled sum.
-/
namespace Talmud.TwoOnionHarvests
open Catalog

def test (v : Person) (a b x y : Nat) := v=«rabbi-yirmeyah» ∧ (a≤x ∧ b≤y)

theorem criterion (a b x y : Nat) (h : x+y=a+b) :
    test «rabbi-yirmeyah» a b x y ↔ x=a ∧ y=b := by
  simp [test] at * <;> grind

theorem boundary (a b x y : Nat) (q : a+b≤x+y) (k : ¬test «rabbi-yirmeyah» a b x y) :
    (x<a ∧ b<y) ∨ (y<b ∧ a<x) := by
  simp [test] at * <;> grind

end Talmud.TwoOnionHarvests
