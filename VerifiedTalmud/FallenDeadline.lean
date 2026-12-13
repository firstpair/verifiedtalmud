import VerifiedTalmud.Catalog

namespace Talmud.FallenDeadline
open Catalog
set_option autoImplicit false

def liable (p : Person) (notice fall : Nat) :=
  p = «rabbi-oshaya» ∧ notice + 30 < fall

theorem postpone (a b t : Nat) : (liable «rabbi-oshaya» a t ∧ ¬liable «rabbi-oshaya» b t) ↔ a+30 < t ∧ t ≤ b+30 := by
  unfold liable at *
  grind

theorem onset (d t : Nat) : (¬liable «rabbi-oshaya» d t ∧ liable «rabbi-oshaya» d (t+1)) ↔ t = d+30 := by
  unfold liable at *
  grind

end Talmud.FallenDeadline
