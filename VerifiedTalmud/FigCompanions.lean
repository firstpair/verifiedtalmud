import VerifiedTalmud.Catalog

namespace Talmud.FigCompanions
open Catalog
set_option autoImplicit false

def oath (p : Person) (r t c : Prop) := p=«rav-assi» ∧ ((r → ¬t) ∧ c)

theorem rival (r t c : Prop) (x : oath «rav-assi» r t c) (y : r ∨ t) : c ∧ ¬(r ↔ t) := by
  unfold oath at *
  grind

theorem sincere (c : Prop) : (oath «rav-assi» True False c ∧ oath «rav-assi» False True c) ↔ c := by
  unfold oath at *
  grind

end Talmud.FigCompanions
