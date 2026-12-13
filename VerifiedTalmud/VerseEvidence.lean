import VerifiedTalmud.Catalog

namespace Talmud.VerseEvidence
open Catalog
set_option autoImplicit false

def answer (p : Person) (a v : Prop) := p=«abaye» ∧ (a ∨ v)

theorem objection (a v : Prop) (x : answer «abaye» a v) (y : ¬a) : v ∧ ¬(answer «abaye» a False) := by
  unfold answer at *
  grind

theorem parallel (v w : Prop) : (answer «abaye» False v ∧ ¬answer «abaye» False w) ↔ v ∧ ¬w := by
  unfold answer at *
  grind

end Talmud.VerseEvidence
