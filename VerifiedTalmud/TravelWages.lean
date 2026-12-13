import VerifiedTalmud.Catalog

namespace Talmud.TravelWages
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 8:4:4.
MODELING: In the unsuccessful delivery case compare the named-place example with Lakish's interpretation requiring that it was shown. Payment is modeled once the trip was made. -/

def examplePay (named : Prop) (delivered : Prop) := delivered ∨ named

def interpretation (p : Person) (shown : Prop) (delivered : Prop) := p=«rabbi-shimon-b-lakish» ∧ (delivered ∨ shown)

theorem conditionOnIdentification (shown : Prop) (named : Prop) (delivered : Prop) : ¬delivered → ((examplePay named delivered ↔ interpretation «rabbi-shimon-b-lakish» shown delivered) ↔ (named ↔ shown)) := by
  unfold examplePay interpretation at *
  grind

theorem limitedEvidence (shown : Prop) (named : Prop) (delivered : Prop) : examplePay named delivered ∧ ¬interpretation «rabbi-shimon-b-lakish» shown delivered ↔ named ∧ ¬shown ∧ ¬delivered := by
  unfold examplePay interpretation at *
  grind

end Talmud.TravelWages
