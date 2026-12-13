import VerifiedTalmud.Catalog

namespace Talmud.WalletWitnesses
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 5:2:4.
MODELING: Restrict to the counting example, distinguishing wallet versus bundle at the source from the harmless destination disagreement. -/

def ravVoid (p : Person) (groups : Prop) (sourceConflict : Prop) := p=rav ∧ sourceConflict ∧ ¬groups

def johnVoid (p : Person) (sourceConflict : Prop) := p=«rabbi-yochanan-b-napacha» ∧ sourceConflict

theorem disputeLocation (groups : Prop) (sourceConflict : Prop) : johnVoid «rabbi-yochanan-b-napacha» sourceConflict ∧ ¬ravVoid rav groups sourceConflict ↔ groups ∧ sourceConflict := by
  unfold ravVoid johnVoid at *
  grind

theorem commonRejection (groups : Prop) (sourceConflict : Prop) : johnVoid «rabbi-yochanan-b-napacha» sourceConflict ∧ ravVoid rav groups sourceConflict ↔ sourceConflict ∧ ¬groups := by
  unfold ravVoid johnVoid at *
  grind

end Talmud.WalletWitnesses
