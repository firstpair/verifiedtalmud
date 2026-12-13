import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 87a:11-13. The Mishnah compares a partial admission on a thousand-zuz settlement with denial contradicted by a witness.
MODEL: Assume one maneh equals one hundred zuz. Let a be admitted receipts and x the outstanding balance claimed. Use w to indicate the witness in the alternative case. Both are examples requiring an oath.
-/
namespace Talmud.SettlementOathBalances
open Catalog

def test (w : Prop) (a x : Nat) := a+x=1000 ∧ ((w ∧ a=0) ∨ (¬w ∧ a=100))

theorem criterion (a x : Nat) (h : test False a x) :
    x=900 ∧ test True 0 (x+a) := by
  simp [test] at * <;> omega

theorem boundary (a b x y : Nat) (h : test False a x) (k : test True b y) :
    x<y ∧ y-x=a-b ∧ y-x=100 := by
  simp [test] at * <;> omega

end Talmud.SettlementOathBalances
