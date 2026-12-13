import VerifiedTalmud.Catalog

namespace Talmud.LetterAggregation
open Catalog

/- SOURCE: Keritot 16b:14.
MODELING: Two letters are fixed, with sameDay denoting the same Sabbath. Reconstruct Gamliel's ruling across lapses and his concession about different Sabbaths. Compare with the Sages' more restrictive test. -/

def joined (p : Person) (sameDay : Prop) := p=«rabban-gamliel» ∧ sameDay

def strict (sameDay : Prop) (oneLapse : Prop) := sameDay ∧ oneLapse

theorem distinguishingInterruption (sameDay : Prop) (oneLapse : Prop) : joined «rabban-gamliel» sameDay ∧ ¬strict sameDay oneLapse ↔ sameDay ∧ ¬oneLapse := by
  unfold joined strict at *
  grind

theorem priorityOfSeparation (sameDay : Prop) (oneLapse : Prop) : ¬joined «rabban-gamliel» sameDay ∧ ¬strict sameDay oneLapse ↔ ¬sameDay := by
  unfold joined strict at *
  grind

end Talmud.LetterAggregation
