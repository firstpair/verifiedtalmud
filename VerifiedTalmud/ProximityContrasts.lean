import VerifiedTalmud.Catalog

namespace Talmud.ProximityContrasts
open Catalog
set_option autoImplicit false

def advice (p : Person) (s v r : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((s → v) ∧ (¬s → ¬r))

theorem joint (s v r : Prop) (x : advice «rabbi-shimon-b-lakish» s v r) (h : v ↔ r) : (s ↔ v) ∧ (s ↔ r) := by
  unfold advice at *
  grind

theorem asymmetry : advice «rabbi-shimon-b-lakish» True True False ∧ advice «rabbi-shimon-b-lakish» False True False := by
  unfold advice at *
  grind

end Talmud.ProximityContrasts
