import VerifiedTalmud.Catalog

namespace Talmud.GraveObjection
open Catalog
set_option autoImplicit false

def within (p : Person) (d r : Nat) := p=«rav-chisda» ∧ (d<r)

theorem contrast (a b r : Nat) (x : within «rav-chisda» a r) (y : ¬within «rav-chisda» b r) : a<b ∧ ¬within «rav-chisda» b a := by
  unfold within at *
  grind

theorem feasible (a b : Nat) : (∃ r, within «rav-chisda» a r ∧ ¬within «rav-chisda» b r) ↔ a<b := by
  unfold within at *
  grind

end Talmud.GraveObjection
