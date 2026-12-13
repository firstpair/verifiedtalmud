import VerifiedTalmud.Catalog

namespace Talmud.RecoveredSellerProceeds
open Catalog

/- SOURCE: Bava Batra 149a:2.
MODELING: Follow the English assignment of Rav's two reports to intact proceeds and discharge of debt. Treat these as two possible uses rather than an exhaustive law for partial spending. -/

def first (p : Person) (intact : Prop) (retracts : Prop) := p=rav ∧ (intact → retracts)

def second (p : Person) (paidDebt : Prop) (retracts : Prop) := p=rav ∧ (paidDebt → ¬retracts)

theorem consistencyRequirement (intact : Prop) (paidDebt : Prop) (retracts : Prop) : first rav intact retracts → second rav paidDebt retracts → intact → ¬paidDebt := by
  unfold first second at *
  grind

theorem recoveringTheUse (intact : Prop) (paidDebt : Prop) (retracts : Prop) : intact ∨ paidDebt → first rav intact retracts → second rav paidDebt retracts → (intact ↔ retracts) ∧ (paidDebt ↔ ¬retracts) := by
  unfold first second at *
  grind

end Talmud.RecoveredSellerProceeds
