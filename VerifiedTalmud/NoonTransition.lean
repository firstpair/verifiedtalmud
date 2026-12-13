import VerifiedTalmud.Catalog

namespace Talmud.NoonTransition
open Catalog
set_option autoImplicit false

def transition (p : Person) (a n d : Nat) := p=«rav-huna-b-r-yehoshua» ∧ (a<n ∧ n<d)

theorem gap (a n d : Nat) (x : transition «rav-huna-b-r-yehoshua» a n d) : 2≤d-a ∧ ¬transition «rav-huna-b-r-yehoshua» d n a := by
  unfold transition at *
  grind

theorem shift (a n d k : Nat) (x : transition «rav-huna-b-r-yehoshua» a n d) : transition «rav-huna-b-r-yehoshua» (a+k) n d ↔ k<n-a := by
  unfold transition at *
  grind

end Talmud.NoonTransition
