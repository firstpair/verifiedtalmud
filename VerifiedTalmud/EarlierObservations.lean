import VerifiedTalmud.Catalog

namespace Talmud.EarlierObservations
open Catalog

/- SOURCE: Ketubot 28b:10–12.
MODELING: Yohanan ben Beroka's account infers care from anticipation of conversion. A financial claim remains outside the accepted class. Track the presumption and the scope restriction separately. -/

def earlierObservations (p : Person) (expectation : Prop) (careful : Prop) (monetary : Prop) (credible : Prop) := p=«rabbi-yohanan-b-berokah» ∧ ((expectation → careful) ∧ (credible ↔ careful ∧ ¬monetary))

theorem criterion (expectation : Prop) (careful : Prop) (monetary : Prop) (credible : Prop) (h : earlierObservations «rabbi-yohanan-b-berokah» expectation careful monetary credible) (a : expectation) : credible ↔ ¬monetary := by
  unfold earlierObservations at *
  grind

theorem consequence (expectation : Prop) (careful : Prop) (monetary : Prop) (credible : Prop) (h : earlierObservations «rabbi-yohanan-b-berokah» expectation careful monetary credible) (m : ¬monetary) (c : ¬credible) : ¬expectation ∧ ¬careful := by
  unfold earlierObservations at *
  grind

end Talmud.EarlierObservations
