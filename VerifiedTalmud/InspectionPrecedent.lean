import VerifiedTalmud.Catalog

namespace Talmud.InspectionPrecedent
open Catalog

/- SOURCE: Beitzah 27a:4–5.
MODELING: Compare the usual priority reported for Yehuda over Simeon with Zeira's particular ruling for Simeon. Each opinion is a verdict on examination. Leave the alternative names of the first messengers open. -/

def ordinary (p : Person) (judah : Prop) (decision : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (decision ↔ judah)

def particular (p : Person) (simeon : Prop) (decision : Prop) := p=«rav-zera» ∧ (decision ↔ simeon)

theorem needForAnException (judah : Prop) (simeon : Prop) (decision : Prop) : ¬(judah ↔ simeon) → ¬(ordinary «rabbi-yehudah-b-ilai» judah decision ∧ particular «rav-zera» simeon decision) := by
  unfold ordinary particular at *
  grind

theorem whenTransmissionMatters (judah : Prop) (simeon : Prop) (decision : Prop) : (ordinary «rabbi-yehudah-b-ilai» judah decision ↔ particular «rav-zera» simeon decision) ↔ (judah ↔ simeon) := by
  unfold ordinary particular at *
  grind

end Talmud.InspectionPrecedent
