import VerifiedTalmud.Catalog

namespace Talmud.PitPassage
open Catalog
set_option autoImplicit false

def compatible (p : Person) (d b s : Prop) := p=«rav-ashi» ∧ (d ∧ (¬b ∨ s))

theorem block (d b s : Prop) (h : b) : (compatible «rav-ashi» d b s ↔ d ∧ s) := by
  unfold compatible at *
  grind

theorem contrast (b s : Prop) (h : s) : compatible «rav-ashi» True b s ∧ ¬compatible «rav-ashi» False b s := by
  unfold compatible at *
  grind

end Talmud.PitPassage
