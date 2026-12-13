import VerifiedTalmud.Catalog

namespace Talmud.LibationAlternatives
open Catalog
set_option autoImplicit false

def consecrated (p : Person) (a : Prop) (i o : Nat) := p=«rabbi-elazar-b-shimon» ∧ (3≤i ∨ (a ∧ 3≤i+o))

theorem excess (i o : Nat) : (consecrated «rabbi-elazar-b-shimon» True i o ∧ ¬ consecrated «rabbi-elazar-b-shimon» False i o) ↔ i<3 ∧ 3-i≤o := by
  unfold consecrated at *
  grind

theorem threshold (i o : Nat) (h : consecrated «rabbi-elazar-b-shimon» False i o) : consecrated «rabbi-elazar-b-shimon» True i 0 ∧ consecrated «rabbi-elazar-b-shimon» False i (o+1) := by
  unfold consecrated at *
  grind

end Talmud.LibationAlternatives
