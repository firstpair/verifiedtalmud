import VerifiedTalmud.Catalog

namespace Talmud.EarlierContact
open Catalog
set_option autoImplicit false

def effective (p : Person) (a : Prop) (i t : Nat) := p=«abaye» ∧ (i=t ∨ i<t ∧ a)

theorem dispute (a : Prop) (i t : Nat) : ¬(effective «abaye» a i t ↔ effective «abaye» (¬a) i t) ↔ i<t := by
  unfold effective at *
  grind

theorem shift (i t k : Nat) (x : i≤t) : effective «abaye» False i (t+k) ↔ i=t ∧ k=0 := by
  unfold effective at *
  grind

end Talmud.EarlierContact
