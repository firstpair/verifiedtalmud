import VerifiedTalmud.Catalog

namespace Talmud.MatchedReturn
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:3:25.
MODELING: Use Avina's qualification of the return permission as transmitted in the name of Rav Jeremiah. Compare the qualified permission to a blanket exemption for return travel. -/

def qualified (p : Person) (returning : Prop) (same : Prop) := p=«rabbi-avina» ∧ returning ∧ ¬same

theorem additionalRestriction (returning : Prop) (same : Prop) : returning ∧ ¬qualified «rabbi-avina» returning same ↔ returning ∧ same := by
  unfold qualified at *
  grind

theorem whenEvidenceMatters (returning : Prop) : ¬(qualified «rabbi-avina» returning False ↔ qualified «rabbi-avina» returning True) ↔ returning := by
  unfold qualified at *
  grind

end Talmud.MatchedReturn
