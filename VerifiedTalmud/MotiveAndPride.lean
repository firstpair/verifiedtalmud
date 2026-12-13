import VerifiedTalmud.Catalog

namespace Talmud.MotiveAndPride
open Catalog

/- SOURCE: Bava Batra 10b:10.
MODELING: Gamliel’s homily as conditional reasoning about the motive attributed in this reading, not a factual generalization about donors. -/

def reading (p : Person) (gift : Prop) (pride : Prop) (judgment : Prop) := p=«rabban-gamliel» ∧ (gift → pride) ∧ (pride → judgment)

theorem linkedConsequence (gift : Prop) (pride : Prop) (judgment : Prop) : reading «rabban-gamliel» gift pride judgment → ¬judgment → ¬gift := by
  unfold reading at *
  grind

theorem premiseSeparation (gift : Prop) (pride : Prop) (judgment : Prop) : gift → ¬judgment → ((gift → pride) ↔ ¬(pride → judgment)) := by
  grind

end Talmud.MotiveAndPride
