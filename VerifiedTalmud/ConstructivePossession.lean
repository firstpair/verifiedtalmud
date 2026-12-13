import VerifiedTalmud.Catalog

namespace Talmud.ConstructivePossession
open Catalog
set_option autoImplicit false

def responsible (p : Person) (o b t : Prop) (h : Nat) := p=«rabbi-elazar-b-pedat» ∧ (o ∨ b ∨ (t ∧ 6≤h))

theorem constructive (o b t : Prop) (h : Nat) (x : ¬o) (y : responsible «rabbi-elazar-b-pedat» o b t h) (z : ¬b) : t ∧ 6≤h := by
  unfold responsible at *
  grind

theorem switch (b t : Prop) (h : Nat) : (responsible «rabbi-elazar-b-pedat» False b t (h+1) ∧ ¬responsible «rabbi-elazar-b-pedat» False b t h) ↔ t ∧ ¬b ∧ h=5 := by
  unfold responsible at *
  grind

end Talmud.ConstructivePossession
