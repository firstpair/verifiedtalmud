import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 9b:2. Rav Huna son of Rav Yehoshua distinguishes ordinary from extreme poverty in comparing Rabbi Shimon and Rabbi Akiva.
MODEL: Count exemptions among otherwise covered cases in the two tiers only. Exclude Temple defilement from this comparison. Let n be ordinary poverty and m extreme poverty.
-/
namespace Talmud.PovertyTierReconciliation
open Catalog

def test (v : Person) (n m x : Nat) := v=«shimon-bar-yochai» ∧ x=m ∨ v=«rabbi-akiva» ∧ x=n+m

theorem criterion (n m x z : Nat) (p : test «shimon-bar-yochai» n m x) (q : test «rabbi-akiva» n m z) :
    x≤z ∧ z-x=n ∧ (z=x ↔ n=0) := by
  simp [test,«shimon-bar-yochai»,«rabbi-akiva»] at * <;> grind

theorem boundary (n m x z y : Nat) (p : test «shimon-bar-yochai» n m x) (q : test «rabbi-akiva» n m z) :
    test «shimon-bar-yochai» (n-y) (x+y) z ↔ y=n := by
  simp [test,«shimon-bar-yochai»,«rabbi-akiva»] at * <;> omega

end Talmud.PovertyTierReconciliation
