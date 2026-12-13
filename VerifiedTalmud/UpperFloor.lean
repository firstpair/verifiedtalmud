import VerifiedTalmud.Catalog

namespace Talmud.UpperFloor
open Catalog
set_option autoImplicit false

def shield (p : Person) (o : Prop) (h : Nat) := p=«shimon-bar-yochai» ∧ ((o ∧ 3≤h) ∨ (¬o ∧ 1≤h))

theorem separate (h : Nat) : (¬ shield «shimon-bar-yochai» True h ∧ shield «shimon-bar-yochai» False h) ↔ h=1 ∨ h=2 := by
  unfold shield at *
  grind

theorem repair (h k : Nat) (a : shield «shimon-bar-yochai» False h) (b : ¬ shield «shimon-bar-yochai» True h) : (shield «shimon-bar-yochai» True (h+k) ↔ 3-h≤k) ∧ shield «shimon-bar-yochai» True (h+2) := by
  unfold shield at *
  grind

end Talmud.UpperFloor
