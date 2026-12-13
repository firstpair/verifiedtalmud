import VerifiedTalmud.Catalog
/-! 19b:5–6. DISPUTE Each episode ends with awareness of possible error. Iterate the two counting rules for an arbitrary finite number of such episodes. -/
namespace Talmud.UncertainEpisodes
open Catalog

def offerings (p : Person) (episodes : Nat) :=
  if p = «rabi» then episodes else min 1 episodes

theorem agreement (n : Nat) : offerings «rabi» n = offerings «shimon-bar-yochai» n ↔ n ≤ 1 := by
  have h : «shimon-bar-yochai» ≠ «rabi» := by decide
  simp [offerings,h] <;> omega

theorem excess (n : Nat) : offerings «rabi» n - offerings «shimon-bar-yochai» n = n-1 := by
  have h : «shimon-bar-yochai» ≠ «rabi» := by decide
  simp [offerings,h] <;> omega

theorem separated (m n : Nat) (a : m > 0) (b : n > 0) :
    offerings «rabi» (m+n) = offerings «rabi» m + offerings «rabi» n ∧
    offerings «shimon-bar-yochai» (m+n) + 1 = offerings «shimon-bar-yochai» m + offerings «shimon-bar-yochai» n := by
  have h : «shimon-bar-yochai» ≠ «rabi» := by decide
  simp [offerings,h] <;> omega

end Talmud.UncertainEpisodes
