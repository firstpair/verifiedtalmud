import VerifiedTalmud.Catalog

namespace Talmud.StoredVinegar
open Catalog

/- SOURCE: Avodah Zarah 32a:1.
MODELING: Rav Ashi's exception relies on spoilage under storage. Assume the sample being assessed is sound. No converse about fresh vinegar is assumed. -/

def premise (p : Person) (stored : Prop) (added : Prop) (spoiled : Prop) := p=«rav-ashi» ∧ (stored ∧ added → spoiled)

theorem negativeEvidence (stored : Prop) (added : Prop) (spoiled : Prop) : premise «rav-ashi» stored added spoiled → stored → ¬spoiled → ¬added := by
  unfold premise at *
  grind

theorem weakEvidenceOutsideStorage (stored : Prop) : premise «rav-ashi» stored True False ∧ premise «rav-ashi» stored False False ↔ ¬stored := by
  unfold premise at *
  grind

end Talmud.StoredVinegar
