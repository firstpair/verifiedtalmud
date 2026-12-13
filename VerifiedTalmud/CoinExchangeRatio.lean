import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 98a:2. Rav Pappa and Rav Huna son of Rav Yehoshua use ten old coins for eight new.
MODEL: Test exact equality at the reported boundary using whole coins. Exclude other market adjustments.
-/
namespace Talmud.CoinExchangeRatio
open Catalog

def test (v : Person) (old fresh : Nat) := (v=«rav-pappa» ∨ v=«rav-huna-b-r-yehoshua») ∧ 8*old=10*fresh

theorem lattice (a b : Nat) :
    test «rav-pappa» a b ↔ a%5=0 ∧ b=4*(a/5) := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> omega

theorem recovery (a b d : Nat) (h : test «rav-huna-b-r-yehoshua» a b) (k : d=a-b) :
    a=5*d ∧ b=4*d := by
  simp [test,«rav-pappa»,«rav-huna-b-r-yehoshua»] at * <;> omega

end Talmud.CoinExchangeRatio
