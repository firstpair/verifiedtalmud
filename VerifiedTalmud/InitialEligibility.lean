import VerifiedTalmud.Catalog

namespace Talmud.InitialEligibility
open Catalog
set_option autoImplicit false

def conditions (p : Person) (d k : Prop) := p=«rabbi-meir» ∧ (¬d ∧ ¬k)

theorem joint (d k : Prop) (x : conditions «rabbi-meir» d k) : ¬(d ∨ k) ∧ ¬(¬d → k) := by
  unfold conditions at *
  grind

theorem general (d k : Prop) : ((d ∨ ¬k) ∧ ¬conditions «rabbi-meir» d k) ↔ d := by
  unfold conditions at *
  grind

end Talmud.InitialEligibility
