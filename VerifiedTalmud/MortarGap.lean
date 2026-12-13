import VerifiedTalmud.Catalog

namespace Talmud.MortarGap
open Catalog
set_option autoImplicit false

def version (p : Person) (m g u : Nat) := p=«abaye» ∧ (m=u ∧ u<g ∨ m<u ∧ g=u)

theorem order (m g u : Nat) (x : version «abaye» m g u) : m<g ∧ (m=u ↔ g≠u) := by
  unfold version at *
  grind

theorem two (m g : Nat) (h : m<g) : version «abaye» m g m ∧ version «abaye» m g g ∧ m≠g := by
  unfold version at *
  grind

end Talmud.MortarGap
