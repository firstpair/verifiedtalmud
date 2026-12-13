import VerifiedTalmud.Catalog

namespace Talmud.ReedContext
open Catalog
set_option autoImplicit false

def permission (p : Person) (e a t : Nat) := p=«rabbah-b-nachmani» ∧ (e≤a ∧ a≤t)

theorem continuation (e a t k : Nat) (x : permission «rabbah-b-nachmani» e a t) : permission «rabbah-b-nachmani» e a (t+k) ∧ ¬t<e := by
  unfold permission at *
  grind

theorem contrast (e a t : Nat) (x : permission «rabbah-b-nachmani» e a t) (y : e>0) : e-1<e ∧ ¬permission «rabbah-b-nachmani» e a (e-1) ∧ e≤t := by
  unfold permission at *
  grind

end Talmud.ReedContext
