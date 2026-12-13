import VerifiedTalmud.Catalog

namespace Talmud.IndependentCivilWitnesses
open Catalog

/- SOURCE: Makkot 6b:6–7.
MODELING: Within separate observation cases compare Rava's two routes to joinder with Nahman's acceptance of independent testimony in monetary law. No conclusion on the following objection. -/

def joined (p : Person) (bothSee : Prop) (seenTogether : Prop) := p=rava ∧ (bothSee ∨ seenTogether)

def accepted (p : Person) (bothSee : Prop) (seenTogether : Prop) (civil : Prop) := p=«rav-nachman-b-yaakov» ∧ (civil ∨ bothSee ∨ seenTogether)

theorem additionalReach (bothSee : Prop) (seenTogether : Prop) (civil : Prop) : accepted «rav-nachman-b-yaakov» bothSee seenTogether civil ∧ ¬joined rava bothSee seenTogether ↔ civil ∧ ¬bothSee ∧ ¬seenTogether := by
  unfold joined accepted at *
  grind

theorem domainSensitivity (bothSee : Prop) (seenTogether : Prop) : (accepted «rav-nachman-b-yaakov» bothSee seenTogether True ↔ accepted «rav-nachman-b-yaakov» bothSee seenTogether False) ↔ joined rava bothSee seenTogether := by
  unfold joined accepted at *
  grind

end Talmud.IndependentCivilWitnesses
