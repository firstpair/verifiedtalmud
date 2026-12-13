import VerifiedTalmud.Catalog

namespace Talmud.TransferMoment
open Catalog
set_option autoImplicit false

def simul (p : Person) (f a t : Nat) := p=«rabbi-abba» ∧ (f=a ∧ t≤a)

theorem sequence (f a t : Nat) (x : simul «rabbi-abba» f a t) : ¬(a<f) ∧ (t<f ↔ t<a) := by
  unfold simul at *
  grind

theorem witness (f a : Nat) : (∃ t : Nat, simul «rabbi-abba» f a t ∧ a≤t ∧ t<f) ↔ False := by
  unfold simul
  grind

end Talmud.TransferMoment
