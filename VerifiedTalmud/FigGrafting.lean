import VerifiedTalmud.Catalog

namespace Talmud.FigGrafting
open Catalog
set_option autoImplicit false

def kinds (p : Person) (d k b : Prop) := p=«rabbi-ila-jerusalem» ∧ ((k → d) ∧ (b ↔ k))

theorem exclusion (d k b : Prop) (h : kinds «rabbi-ila-jerusalem» d k b) : (b → d) ∧ (d ∧ ¬b ↔ d ∧ ¬k) := by
  unfold kinds at *
  grind

theorem figs (b : Prop) : (kinds «rabbi-ila-jerusalem» True False b ↔ ¬b) ∧ ¬kinds «rabbi-ila-jerusalem» False True b := by
  unfold kinds at *
  grind

end Talmud.FigGrafting
