import VerifiedTalmud.Catalog

namespace Talmud.NapkinDistinction
open Catalog

/- SOURCE: Chullin 107b:2–3.
MODELING: Model Shmuel’s teaching as two categories. PureFood denotes the separate non-teruma purity category. The teaching is silent on outsiders. -/

def categories (p : Person) (teruma : Prop) (pureFood : Prop) (permitted : Prop) := p=«shmuel-(amora)» ∧ (teruma → permitted) ∧ (pureFood → ¬permitted)

theorem categoriesSeparate (teruma : Prop) (pureFood : Prop) (permitted : Prop) : categories «shmuel-(amora)» teruma pureFood permitted → ¬(teruma ∧ pureFood) := by
  unfold categories at *
  grind

theorem classFromDecision (teruma : Prop) (pureFood : Prop) (permitted : Prop) : categories «shmuel-(amora)» teruma pureFood permitted → teruma ∨ pureFood → (permitted ↔ teruma) ∧ (¬permitted ↔ pureFood) := by
  unfold categories at *
  grind

end Talmud.NapkinDistinction
