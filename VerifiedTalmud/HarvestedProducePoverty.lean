import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 1:5:7. The reports contrast treatment of poor and rich purchasers of harvested produce in a poor-tithe year.
MODEL: The witness distinguishes Rabbi and Rabbi Yehuda HaNasi by title. Leave personal identification open. Let r and p count rich and poor cases, x and y the numbers subject to collection on the two views.
-/
namespace Talmud.HarvestedProducePoverty
open Catalog

def test (r p x y : Nat) := x=r+p ∧ y=r

theorem criterion (r p x y : Nat) (q : test r p x y) :
    x-y=p ∧ (x=y ↔ p=0) := by
  simp [test] at * <;> grind

theorem boundary (r p x y k : Nat) (q : test r p x y) (h : k≤r) :
    test (r-k) (p+k) x (y-k) ∧ x-(y-k)=p+k := by
  simp [test] at * <;> grind

end Talmud.HarvestedProducePoverty
