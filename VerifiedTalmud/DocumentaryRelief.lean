import VerifiedTalmud.Catalog

namespace Talmud.DocumentaryRelief
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 9:9:1.
MODELING: Compare two otherwise qualifying claims with the separate documentary requirements. Apply Rabban Shimon ben Gamliel's relaxation in the period of danger and thereafter. -/

def wife (p : Person) (danger : Prop) (divorceDoc : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (danger ∨ divorceDoc)

def creditor (p : Person) (danger : Prop) (prozbol : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (danger ∨ prozbol)

theorem asymmetricAccess (danger : Prop) (divorceDoc : Prop) (prozbol : Prop) : ¬(wife «rabban-shimon-b-gamliel-(ii)» danger divorceDoc ↔ creditor «rabban-shimon-b-gamliel-(ii)» danger prozbol) ↔ ¬danger ∧ ¬(divorceDoc ↔ prozbol) := by
  unfold wife creditor at *
  grind

theorem effectOnJointRecovery (divorceDoc : Prop) (prozbol : Prop) : ¬((wife «rabban-shimon-b-gamliel-(ii)» True divorceDoc ∧ creditor «rabban-shimon-b-gamliel-(ii)» True prozbol) ↔ (wife «rabban-shimon-b-gamliel-(ii)» False divorceDoc ∧ creditor «rabban-shimon-b-gamliel-(ii)» False prozbol)) ↔ ¬divorceDoc ∨ ¬prozbol := by
  unfold wife creditor at *
  grind

end Talmud.DocumentaryRelief
