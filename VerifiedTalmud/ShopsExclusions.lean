import VerifiedTalmud.Catalog

namespace Talmud.ShopsExclusions
open Catalog

/- SOURCE: Jerusalem Talmud Peah 1:5:4.
MODELING: Test the two exclusions in the shops analogy to Akiva. Do not attribute the shops’ conduct to him. For each actor the cited exemption defeats payment. -/

def analogy (p : Person) (buyerExempt : Prop) (vendorExempt : Prop) (buyerPays : Prop) (vendorPays : Prop) := p=Person.akiva ∧ (buyerExempt → ¬buyerPays) ∧ (vendorExempt → ¬vendorPays)

theorem coverageGap (buyerExempt : Prop) (vendorExempt : Prop) (buyerPays : Prop) (vendorPays : Prop) : analogy Person.akiva buyerExempt vendorExempt buyerPays vendorPays → buyerExempt → vendorExempt → ¬(buyerPays ∨ vendorPays) := by
  unfold analogy at *
  grind

theorem oneRemainingChannel (buyerExempt : Prop) (vendorExempt : Prop) (buyerPays : Prop) (vendorPays : Prop) : analogy Person.akiva buyerExempt vendorExempt buyerPays vendorPays → vendorExempt → buyerPays ∨ vendorPays → buyerPays ∧ ¬buyerExempt := by
  unfold analogy at *
  grind

end Talmud.ShopsExclusions
