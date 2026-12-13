import VerifiedTalmud.Catalog

namespace Talmud.RoyalInscription
open Catalog

/- SOURCE: Sanhedrin 82a:5–6.
MODELING: Evaluate the identification with Jehoiakim from recurrence. A predicted sign gives necessity, whereas identification by that sign needs exclusivity. No historical claim. -/

def prediction (p : Person) (identified : Prop) (returning : Prop) := p=«jehoiakim» ∧ (identified → returning)

theorem nonuniqueEvidence (returning : Prop) : returning → prediction «jehoiakim» True returning ∧ prediction «jehoiakim» False returning := by
  unfold prediction at *
  grind

theorem identifyingPremise (identified : Prop) (returning : Prop) : prediction «jehoiakim» identified returning → ((identified ↔ returning) ↔ (returning → identified)) := by
  unfold prediction at *
  grind

end Talmud.RoyalInscription
