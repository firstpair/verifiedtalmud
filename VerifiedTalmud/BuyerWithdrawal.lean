import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 74b:5-9. Rav Pappa distinguishes a change in market price when interpreting Rabbi Shimon.
MODEL: Restrict to falling or unchanged prices without a favorable-price clause. Model availability of withdrawal, not its moral consequences.
-/
namespace Talmud.BuyerWithdrawal
open Catalog

def test (v : Person) (original current : Nat) := v=«rav-pappa» ∧ current<original

theorem path (a b c : Nat) (h : c≤b) (k : b≤a) :
    test «rav-pappa» a c ↔ test «rav-pappa» a b ∨ test «rav-pappa» b c := by
  simp [test] at * <;> omega

theorem reversal (a b : Nat) (h : test «rav-pappa» a b) :
    ¬test «rav-pappa» a a ∧ b+(a-b)=a ∧ ¬test «rav-pappa» b a := by
  simp [test] at * <;> omega

end Talmud.BuyerWithdrawal
