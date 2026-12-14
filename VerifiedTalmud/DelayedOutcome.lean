import VerifiedTalmud.Catalog

namespace Talmud.DelayedOutcome
open Catalog
set_option autoImplicit false

def consistent (p : Person) (i g d : Prop) := p=«shimon-bar-yochai» ∧ (d ↔ i ∨ g)

theorem ambiguity (g d : Prop) : (consistent «shimon-bar-yochai» True g d ∧ consistent «shimon-bar-yochai» False g d) ↔ d ∧ g := by
  unfold consistent at *
  grind

theorem withoutDelay (i d : Prop) (x : consistent «shimon-bar-yochai» i False d) : (d → i) ∧ (¬d → ¬i) := by
  unfold consistent at *
  grind

end Talmud.DelayedOutcome
