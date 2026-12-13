import VerifiedTalmud.Catalog
/-! 24a:14–16. An internal consistency test for the figurative account. Region labels are not people. No empirical attribution. -/
namespace Talmud.TenMeasures
open Catalog

def account (source : Person) (initial transfer : Nat) :=
  source = «shimon-bar-yochai» ∧ initial = 10 ∧ transfer ≤ initial

theorem remainder (i t : Nat) (h : account «shimon-bar-yochai» i t) :
    i - t = 1 ↔ t = 9 := by
  unfold account at h
  omega

theorem stages (i a b : Nat) (h : account «shimon-bar-yochai» i (a+b)) : (i-a)-b = 1 ↔ a+b = 9 := by
  rw [Nat.sub_sub]
  exact remainder i _ h

theorem witnesses : account «shimon-bar-yochai» 10 9 ∧ 10 - 9 = (1 : Nat) := by
  simp [account]

end Talmud.TenMeasures
