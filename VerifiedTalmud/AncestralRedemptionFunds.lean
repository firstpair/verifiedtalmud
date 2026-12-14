import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 30b:17-18. The passage excludes borrowing, exchanging older property and redeeming by halves.
MODEL: Use newly acquired own funds for full redemption. Compare that requirement to a pooled budget containing borrowed and older assets.
-/
namespace Talmud.AncestralRedemptionFunds
open Catalog

def test (p n : Nat) := p≤n

theorem criterion (p n b x : Nat) :
    p≤n+b+x ∧ ¬test p n ↔ 0<p-n ∧ p-n≤b+x := by
  simp [test] at * <;> grind

theorem boundary (p n k : Nat) (h : ¬test p n) :
    test p (n+k) ↔ p-n≤k ∧ 0<k := by
  simp [test] at * <;> grind

end Talmud.AncestralRedemptionFunds
