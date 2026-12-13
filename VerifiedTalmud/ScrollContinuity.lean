import VerifiedTalmud.Catalog

namespace Talmud.ScrollContinuity
open Catalog

/- SOURCE: Gittin 88a:2–4.
MODELING: Ashi’s intact parchment test differs from the preceding joined-sentence response. Evidence of material continuity does not establish uninterrupted intention. -/

def sheet (p : Person) (intact : Prop) := p=«rav-ashi» ∧ intact

def conservative (intact : Prop) (joined : Prop) (interrupted : Prop) := intact ∧ joined ∧ ¬interrupted

theorem residualUncertainty (intact : Prop) (joined : Prop) (interrupted : Prop) : sheet «rav-ashi» intact ∧ ¬conservative intact joined interrupted ↔ intact ∧ (¬joined ∨ interrupted) := by
  unfold sheet conservative at *
  grind

theorem noReverse (intact : Prop) (joined : Prop) (interrupted : Prop) : conservative intact joined interrupted → sheet «rav-ashi» intact := by
  unfold sheet conservative at *
  grind

end Talmud.ScrollContinuity
