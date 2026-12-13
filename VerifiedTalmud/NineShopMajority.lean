import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 11a:2-4. The nine-shop example illustrates a majority present for counting. The passage then asks about an unquantified majority.
MODEL: Use the English ten-shop illustration with equal weights and strict numerical majority. These deductions do not supply the requested rule for unseen populations.
-/
namespace Talmud.NineShopMajority
open Catalog

def test (favored other : Nat) := other<favored

theorem criterion (k : Nat) (_k : k≤9) :
    test (9-k) (1+k) ↔ k<4 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    test (9+a) (1+b) ↔ b≤a+7 := by
  simp [test] at * <;> grind

end Talmud.NineShopMajority
