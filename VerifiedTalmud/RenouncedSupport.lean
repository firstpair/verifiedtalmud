import VerifiedTalmud.Catalog

namespace Talmud.RenouncedSupport
open Catalog
set_option autoImplicit false

def package (p : Person) (w : Prop) (s e z : Nat) := p=«rav» ∧ ((w ∧ z=e) ∨ (¬w ∧ z=s))

theorem prefer (s e x y : Nat) (a : package «rav» True s e x) (b : package «rav» False s e y) : (y<x ↔ s<e) ∧ x-y=e-s := by
  unfold package at *
  grind

theorem neutral (w : Prop) (s e z : Nat) (a : package «rav» w s e z) : package «rav» (¬w) s e z ↔ e=s := by
  unfold package at *
  grind

end Talmud.RenouncedSupport
