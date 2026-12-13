import VerifiedTalmud.Catalog

namespace Talmud.ExilarchSeat
open Catalog
set_option autoImplicit false

def precedence (p : Person) (l h a : Prop) := p=«rav-huna-the-exilarch» ∧ ((l → h) ∧ ¬a)

theorem seat (l h a : Prop) (x : precedence «rav-huna-the-exilarch» l h a) (y : l) : h ∧ ¬(h → a) := by
  unfold precedence at *
  grind

theorem coffin : precedence «rav-huna-the-exilarch» False False False ∧ ¬precedence «rav-huna-the-exilarch» True False False := by
  unfold precedence at *
  grind

end Talmud.ExilarchSeat
