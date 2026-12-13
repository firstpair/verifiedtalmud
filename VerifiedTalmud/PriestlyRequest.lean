import VerifiedTalmud.Catalog

namespace Talmud.PriestlyRequest
open Catalog
set_option autoImplicit false

def accept (p : Person) (g e s : Prop) := p=«abaye» ∧ g ∧ ¬s ∧ e

theorem exception (g e s : Prop) (a : g ∧ ¬s) : ¬accept «abaye» g e s ↔ ¬e := by
  unfold accept at *
  grind

theorem prior (g e s : Prop) (h : accept «abaye» g e s) : g ∧ ¬accept «abaye» g False s ∧ ¬accept «abaye» g e True := by
  unfold accept at *
  grind

end Talmud.PriestlyRequest
