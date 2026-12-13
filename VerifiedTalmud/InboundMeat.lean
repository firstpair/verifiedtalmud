import VerifiedTalmud.Catalog

namespace Talmud.InboundMeat
open Catalog
set_option autoImplicit false

def entry (p : Person) (i r a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((i → r) ∧ (a → ¬r))

theorem exclude (i r a : Prop) (h : entry «rabbi-yochanan-b-napacha» i r a) (x : i) : ¬a ∧ r := by
  unfold entry at *
  grind

theorem weaker (i a : Prop) : (entry «rabbi-yochanan-b-napacha» i True a ∧ entry «rabbi-yochanan-b-napacha» i False a) ↔ ¬i ∧ ¬a := by
  unfold entry at *
  grind

end Talmud.InboundMeat
