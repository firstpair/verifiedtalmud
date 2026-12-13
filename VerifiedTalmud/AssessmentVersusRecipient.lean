import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 86a:15-18. Rabbi Yehuda distinguishes using an enslaved person as an assessment standard from paying him, while Rabbi Shimon requires the intended target.
MODEL: Fix the intended target as enslaved and the actual recipient as free and distinct. Compare compensation amounts under the two readings using the intended person’s valuation.
-/
namespace Talmud.AssessmentVersusRecipient
open Catalog

def test (v : Person) (n p : Nat) := (v=«rabbi-yehudah-b-ilai» ∧ p=n ∨ v=«shimon-bar-yochai» ∧ p=0)

theorem criterion (n p : Nat) (h : test «rabbi-yehudah-b-ilai» n p) :
    ¬test «shimon-bar-yochai» n p ↔ 0<n := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (n p q : Nat) (h : test «rabbi-yehudah-b-ilai» n p) (k : test «shimon-bar-yochai» n q) :
    p-q=n ∧ (p=q ↔ n=0) := by
  simp [test,«rabbi-yehudah-b-ilai»,«shimon-bar-yochai»] at * <;> grind

end Talmud.AssessmentVersusRecipient
