import VerifiedTalmud.Catalog

namespace Talmud.StartingPurity
open Catalog
set_option autoImplicit false

def initial (p : Person) (i a c : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((a → i) ∧ (c → ¬i))

theorem later (i a c : Prop) (h : initial «rabbi-elazar-b-pedat» i a c) (x : c) : ¬a ∧ ¬i := by
  unfold initial at *
  grind

theorem initialOnly (i c : Prop) : (initial «rabbi-elazar-b-pedat» i True c ∧ initial «rabbi-elazar-b-pedat» i False c) ↔ i ∧ ¬c := by
  unfold initial at *
  grind

end Talmud.StartingPurity
