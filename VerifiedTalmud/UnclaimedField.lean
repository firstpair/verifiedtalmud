import VerifiedTalmud.Catalog

namespace Talmud.UnclaimedField
open Catalog

/- SOURCE: Kiddushin 59a:6–8.
MODELING: Restrict Giddel's acquisition to a sale or accepted gift from the purchaser. The narrative records both refusal to sell and aversion to accepting a gift. -/

def avenues (p : Person) (sale : Prop) (gift : Prop) (accepts : Prop) (takes : Prop) := p=«rav-giddel» ∧ (takes ↔ sale ∨ gift ∧ accepts)

theorem blockedTransfer (sale : Prop) (gift : Prop) (accepts : Prop) (takes : Prop) : avenues «rav-giddel» sale gift accepts takes → ¬sale → ¬accepts → ¬takes := by
  unfold avenues at *
  grind

theorem necessaryChange (sale : Prop) (gift : Prop) (accepts : Prop) (takes : Prop) : avenues «rav-giddel» sale gift accepts takes → takes → (¬accepts → sale) ∧ (¬sale → gift ∧ accepts) := by
  unfold avenues at *
  grind

end Talmud.UnclaimedField
