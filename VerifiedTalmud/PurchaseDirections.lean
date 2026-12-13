import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 151a:4. Rabbi Yose son of Rabbi Yehuda excludes mention of the purchase sum in the messenger instructions.
MODEL: Separate location alternatives from the initial and fallback prices. Count each explicit price clause once.
-/
namespace Talmud.PurchaseDirections
open Catalog

def test (v : Person) (first fallback : Nat) := v=«rabbi-yose-b-yehudah» ∧ first+fallback=0

theorem editCost (a b k : Nat) :
    (∃ x y, x+y≤k ∧ test «rabbi-yose-b-yehudah» (a-x) (b-y)) ↔ a+b≤k := by
  constructor
  · rintro ⟨x,y,f,g⟩; unfold test at g; omega
  · intro h; exact ⟨a,b,h,by simp [test]⟩

theorem twoPrices :
    ¬∃ x y, x+y=1 ∧ test «rabbi-yose-b-yehudah» (1-x) (1-y) := by
  rintro ⟨x,y,f,g⟩; unfold test at g; omega

end Talmud.PurchaseDirections
