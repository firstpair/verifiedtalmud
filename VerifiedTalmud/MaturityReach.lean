import VerifiedTalmud.Catalog

namespace Talmud.MaturityReach
open Catalog
set_option autoImplicit false

def applies (p : Person) (s t : Nat) (r : Prop) := p=«rabbi-abun-jerusalem» ∧ (s≤t ∨ r)

theorem past (s t : Nat) : (applies «rabbi-abun-jerusalem» s t True ∧ ¬applies «rabbi-abun-jerusalem» s t False) ↔ t<s := by
  unfold applies at *
  grind

theorem later (s t u : Nat) (r : Prop) (h : applies «rabbi-abun-jerusalem» s t r) (a : t≤u) : applies «rabbi-abun-jerusalem» s u r ∧ (applies «rabbi-abun-jerusalem» s u False ∨ r) := by
  unfold applies at *
  grind

end Talmud.MaturityReach
