import VerifiedTalmud.Catalog

namespace Talmud.FloatingDirection
open Catalog
set_option autoImplicit false

def moving (p : Person) (a b : Nat) (s : Prop) := p=«rabbi-yaakov-b-zavdi» ∧ (s ∧ (a<b ∨ b<a))

theorem reverse (a b : Nat) (s : Prop) : moving «rabbi-yaakov-b-zavdi» a b s ↔ moving «rabbi-yaakov-b-zavdi» b a s := by
  unfold moving at *
  grind

theorem returnTrip (a b : Nat) (s : Prop) (x : moving «rabbi-yaakov-b-zavdi» a b s) : moving «rabbi-yaakov-b-zavdi» b a s ∧ ¬moving «rabbi-yaakov-b-zavdi» a a s := by
  unfold moving at *
  grind

end Talmud.FloatingDirection
