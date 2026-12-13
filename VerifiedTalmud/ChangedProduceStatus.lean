import VerifiedTalmud.Catalog

namespace Talmud.ChangedProduceStatus
open Catalog

/- SOURCE: Bava Kamma 93b:17–18.
MODELING: Take Abaye's unchanged-status characterization for the authorities listed as a preservation rule. Compare two successive transformations of the same kind, assuming both fall under that rule. Leave the opposed baraitot distinct. -/

def preserve (p : Person) (original : Prop) (intermediate : Prop) := p=abaye ∧ (original ↔ intermediate)

theorem propagationThroughStages (original : Prop) (intermediate : Prop) (finalState : Prop) : preserve abaye original intermediate → preserve abaye intermediate finalState → (original ↔ finalState) := by
  unfold preserve at *
  grind

theorem limitOfReverseInference (original : Prop) (intermediate : Prop) (finalState : Prop) : (original ↔ finalState) → (preserve abaye original intermediate ↔ preserve abaye intermediate finalState) := by
  unfold preserve at *
  grind

end Talmud.ChangedProduceStatus
