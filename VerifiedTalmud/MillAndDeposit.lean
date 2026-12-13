import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 3:4:1. Rabbi Shimon gives demai status to produce deposited with a gentile, matching the milling result.
MODEL: Count lots receiving that specific classification and contrast the earlier deposit rule, holding other categories aside.
-/
namespace Talmud.MillAndDeposit
open Catalog

def test (v : Person) (m d n : Nat) := v=«shimon-bar-yochai» ∧ (n=m+d)

theorem criterion (m d n : Nat) (h : test «shimon-bar-yochai» m d n) :
    n-m=d ∧ (n=m ↔ d=0) := by
  simp [test] at * <;> grind

theorem boundary (m d n k : Nat) (h : test «shimon-bar-yochai» m d n) (q : k≤m) :
    test «shimon-bar-yochai» (m-k) (d+k) n := by
  simp [test] at * <;> grind

end Talmud.MillAndDeposit
