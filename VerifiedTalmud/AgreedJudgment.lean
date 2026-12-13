import VerifiedTalmud.Catalog

namespace Talmud.AgreedJudgment
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:1:7.
MODELING: Separate Yose bar Halafta's disclaimer from the parties' voluntary submission. -/

def submit (p : Person) (partyA : Prop) (partyB : Prop) (knowledge : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬knowledge ∧ partyA ∧ partyB

def condition (partyA : Prop) (partyB : Prop) (knowledge : Prop) := partyA ∧ partyB → knowledge

theorem originalDemand (partyA : Prop) (partyB : Prop) (knowledge : Prop) : submit «rabbi-yose-b-chalafta» partyA partyB knowledge → ¬condition partyA partyB knowledge := by
  unfold submit condition at *
  grind

theorem lossOfAgreement (partyA : Prop) (partyB : Prop) (knowledge : Prop) : ¬knowledge → (condition partyA partyB knowledge ↔ ¬partyA ∨ ¬partyB) := by
  unfold condition at *
  grind

end Talmud.AgreedJudgment
