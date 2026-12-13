import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:2:14. Rabbi Yose son of Rabbi Yehuda requires remaining work and redemption value before sundown.
MODEL: Hold time before sunset fixed and measure both remaining amounts in subunits per peruta. Assume positive unit size k. Test both balances independently.
-/
namespace Talmud.DesignationDoubleBalance
open Catalog

def test (v : Person) (a b k : Nat) := v=«rabbi-yose-b-yehudah» ∧ (0<k ∧ k≤a ∧ k≤b)

theorem criterion (a b k : Nat) (q : test «rabbi-yose-b-yehudah» a b k) :
    2*k≤a+b ∧ (a+b=2*k ↔ a=k ∧ b=k) := by
  simp [test] at * <;> omega

theorem boundary (a b k d : Nat) (h : test «rabbi-yose-b-yehudah» a b k) :
    test «rabbi-yose-b-yehudah» (a-d) (b-d) k ↔ d≤min (a-k) (b-k) := by
  simp [test] at * <;> omega

end Talmud.DesignationDoubleBalance
