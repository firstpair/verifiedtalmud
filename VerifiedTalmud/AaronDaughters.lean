import VerifiedTalmud.Catalog

namespace Talmud.AaronDaughters
open Catalog
set_option autoImplicit false

def routes (p : Person) (a h x : Prop) := p=«abaye» ∧ ((a → x) ∧ (h → x))

theorem redundant (a h x : Prop) (k : routes «abaye» a h x) (y : h) : x ∧ routes «abaye» False h x := by
  unfold routes at *
  grind

theorem limits (a h : Prop) : (routes «abaye» a h False ↔ ¬a ∧ ¬h) ∧ routes «abaye» a h True := by
  unfold routes at *
  grind

end Talmud.AaronDaughters
