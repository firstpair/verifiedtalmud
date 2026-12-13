import VerifiedTalmud.Catalog

namespace Talmud.RecoveredDonor
open Catalog

/- SOURCE: Gittin 9a:3–5.
MODELING: Nahman’s recovered donor can retract the property gift while prior public recognition of freedom blocks retraction as to the person. Model these two consequences separately. -/

def recoveredDonor (p : Person) (recovered : Prop) (recognized : Prop) (propertyRevoked : Prop) (freedomRevoked : Prop) := p=«rav-nachman-b-yaakov» ∧ ((propertyRevoked ↔ recovered) ∧ (freedomRevoked ↔ recovered ∧ ¬recognized))

theorem criterion (recovered : Prop) (recognized : Prop) (propertyRevoked : Prop) (freedomRevoked : Prop) (h : recoveredDonor «rav-nachman-b-yaakov» recovered recognized propertyRevoked freedomRevoked) : (propertyRevoked ∧ ¬freedomRevoked) ↔ recovered ∧ recognized := by
  unfold recoveredDonor at *
  grind

theorem consequence (recovered : Prop) (recognized : Prop) (propertyRevoked : Prop) (freedomRevoked : Prop) (h : recoveredDonor «rav-nachman-b-yaakov» recovered recognized propertyRevoked freedomRevoked) : freedomRevoked → propertyRevoked := by
  unfold recoveredDonor at *
  grind

end Talmud.RecoveredDonor
