import VerifiedTalmud.Catalog

namespace Talmud.JubileeLink
open Catalog
set_option autoImplicit false

def reply (p : Person) (i j s a : Prop) := p=«hillel» ∧ ((j → i) ∧ (s ↔ j) ∧ (a ↔ s))

theorem exile (i j s a : Prop) (h : reply «hillel» i j s a) (x : ¬i) : ¬a ∧ ¬s ∧ ¬j := by
  unfold reply at *
  grind

theorem locality (i j s a b : Prop) (h : reply «hillel» i j s a) (k : reply «hillel» i j s b) : (a ↔ b) ∧ (a → i) ∧ (¬j → ¬b) := by
  unfold reply at *
  grind

end Talmud.JubileeLink
