import VerifiedTalmud.Catalog

namespace Talmud.DisputedSequence
open Catalog
set_option autoImplicit false

def binds (p : Person) (a d : Nat) := p=«rabbi-abahu» ∧ (d<a)

theorem reverseOrder (a d : Nat) (h : a≠d) : (binds «rabbi-abahu» a d ↔ ¬ binds «rabbi-abahu» d a) := by
  unfold binds at *
  grind

theorem later (a d e : Nat) (h : binds «rabbi-abahu» a d) (k : a<e) : ¬ binds «rabbi-abahu» a e ∧ binds «rabbi-abahu» (e+1) e ∧ binds «rabbi-abahu» (e+1) d := by
  unfold binds at *
  grind

end Talmud.DisputedSequence
