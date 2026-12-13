import VerifiedTalmud.Catalog

namespace Talmud.DecreeAcceptance
open Catalog
set_option autoImplicit false

def binding (p : Person) (a t : Nat) (b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (b → t<2*a)

theorem failure (a t : Nat) (b : Prop) (x : binding «rabbi-yochanan-b-napacha» a t b) (h : 2*a≤t) : ¬b ∧ binding «rabbi-yochanan-b-napacha» a t False := by
  unfold binding at *
  grind

theorem margin (a t k : Nat) (x : binding «rabbi-yochanan-b-napacha» a t True) : (binding «rabbi-yochanan-b-napacha» a (t+k) True ↔ k<2*a-t) ∧ ¬ binding «rabbi-yochanan-b-napacha» a (2*a) True := by
  unfold binding at *
  grind

end Talmud.DecreeAcceptance
