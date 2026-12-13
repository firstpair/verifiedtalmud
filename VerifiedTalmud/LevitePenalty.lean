import VerifiedTalmud.Catalog

namespace Talmud.LevitePenalty
open Catalog
set_option autoImplicit false

def access (p : Person) (q g : Prop) := p=«rabbi-akiva» ∧ (q ∧ g)

theorem garden (q g : Prop) : (q ∧ ¬ access «rabbi-akiva» q g) ↔ q ∧ ¬g := by
  unfold access at *
  grind

theorem indistinguishable (q : Prop) : (¬ access «rabbi-akiva» q False ∧ ¬ access «rabbi-akiva» False False) ∧ (access «rabbi-akiva» q True ↔ q) := by
  unfold access at *
  grind

end Talmud.LevitePenalty
