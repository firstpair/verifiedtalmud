import VerifiedTalmud.Catalog

namespace Talmud.AgentPremium
open Catalog
set_option autoImplicit false

def premium (p : Person) (f : Prop) (t a o : Nat) := p=«rav-pappa» ∧ a+o=t ∧ ((f ∧ a=o) ∨ (¬f ∧ a=0))

theorem detect (f : Prop) (t a o : Nat) (x : premium «rav-pappa» f t a o) (h : t>0) : (f ↔ a>0) ∧ o≥a := by
  unfold premium at *
  grind

theorem common (t a o : Nat) : premium «rav-pappa» True t a o ∧ premium «rav-pappa» False t a o ↔ t=0 ∧ a=0 ∧ o=0 := by
  unfold premium at *
  grind

end Talmud.AgentPremium
