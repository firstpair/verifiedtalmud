import VerifiedTalmud.Catalog

namespace Talmud.MerchantAcquisition
open Catalog

/- SOURCE: Eruvin 81a:17–18.
MODELING: Eliezer allows the coin as a route in this eruv arrangement. Contrast the Rabbis’ independent-acquisition requirement, holding a valid alternative transfer sufficient. -/

def permit (p : Person) (coin : Prop) (transfer : Prop) := p=Person.eliezer ∧ (coin ∨ transfer)

def rabbis (transfer : Prop) := transfer

theorem coinOnly (coin : Prop) (transfer : Prop) : permit Person.eliezer coin transfer ∧ ¬rabbis transfer ↔ coin ∧ ¬transfer := by
  unfold permit rabbis at *
  grind

theorem outcomeTest (coin : Prop) (transfer : Prop) : ¬coin → (permit Person.eliezer coin transfer ↔ rabbis transfer) := by
  unfold permit rabbis at *
  grind

end Talmud.MerchantAcquisition
