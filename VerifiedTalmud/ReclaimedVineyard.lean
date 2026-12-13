import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 6a:11-13. Rava associates the extra leaving clause with a vineyard renounced and harvested by the former owner the next morning.
MODEL: Keep the stated four poor gifts apart from tithe. Count categories per independent case, not produce amounts.
-/
namespace Talmud.ReclaimedVineyard
open Catalog

def test (v : Person) (cases : Nat) := if v=«rava» then 4*cases else 0

theorem deficit (n : Nat) :
    5*n-test «rava» n=n := by
  simp [test] at * <;> omega

theorem comparison (m n : Nat) :
    test «rava» n=5*m ↔ 4*n=5*m ∧ n%5=0 := by
  simp [test] at * <;> omega

end Talmud.ReclaimedVineyard
