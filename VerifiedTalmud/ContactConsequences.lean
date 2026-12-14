import VerifiedTalmud.Catalog

namespace Talmud.ContactConsequences
open Catalog

/- SOURCE: Chullin 74b:18–19.
MODELING: Compare Meir's carcass classification with the Sages' narrower effect on sacred foods specified in the translation. Assume contact. Screen only the two consequences here. -/

def meir (p : Person) (contact : Prop) := p=«rabbi-meir» ∧ contact

def decree (contact : Prop) (sacred : Prop) := contact ∧ sacred

theorem divergence (contact : Prop) (sacred : Prop) : ¬(meir «rabbi-meir» contact ↔ decree contact sacred) ↔ contact ∧ ¬sacred := by
  unfold meir decree at *
  grind

theorem noRecoveryFromAgreement (contact : Prop) (sacred : Prop) : (meir «rabbi-meir» contact ∧ decree contact sacred) ↔ contact ∧ sacred := by
  unfold meir decree at *
  grind

end Talmud.ContactConsequences
