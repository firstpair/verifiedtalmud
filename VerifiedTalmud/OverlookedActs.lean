import VerifiedTalmud.Catalog

namespace Talmud.OverlookedActs
open Catalog
set_option autoImplicit false

def review (p : Person) (o m t : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((o ∧ m → t))

theorem consequence (o m t : Prop) (h : review «rabbi-shimon-b-lakish» o m t) (k : ¬t) : ¬o ∨ ¬m := by
  unfold review at *
  grind

theorem scope (o m : Prop) : (review «rabbi-shimon-b-lakish» o m True ∧ ¬review «rabbi-shimon-b-lakish» o m False) ↔ o ∧ m := by
  unfold review at *
  grind

end Talmud.OverlookedActs
