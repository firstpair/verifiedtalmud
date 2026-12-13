import VerifiedTalmud.Catalog

namespace Talmud.SmokingStages
open Catalog
set_option autoImplicit false

def phases (p : Person) (e k : Nat) := p=«rav-huna» ∧ (e<k)

theorem distinct (e k : Nat) (x : phases «rav-huna» e k) : ¬phases «rav-huna» k e ∧ e+1≤k := by
  unfold phases at *
  grind

theorem interrupt (e k t : Nat) (x : phases «rav-huna» e k) : (e≤t ↔ ¬k≤t) ↔ e≤t ∧ t<k := by
  unfold phases at *
  grind

end Talmud.SmokingStages
