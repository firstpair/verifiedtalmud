import VerifiedTalmud.Catalog

namespace Talmud.AlternativeSeverity
open Catalog
set_option autoImplicit false

def rank (p : Person) (s b x : Nat) := p=«rabbi-abahu» ∧ x<b ∧ b<s ∨ p=«shimon-bar-yochai» ∧ x<s ∧ s<b

theorem no_shared_order (s b x y : Nat) (a : rank «rabbi-abahu» s b x) (d : rank «shimon-bar-yochai» s b y) : False := by
  have distinct : «rabbi-abahu» ≠ «shimon-bar-yochai» := by decide
  unfold rank at *
  grind

theorem lower_bound (s b x : Nat) (h : rank «rabbi-abahu» s b x ∨ rank «shimon-bar-yochai» s b x) : x < min s b ∧ x+2 ≤ max s b := by
  have distinct : «rabbi-abahu» ≠ «shimon-bar-yochai» := by decide
  unfold rank at *
  grind

end Talmud.AlternativeSeverity
