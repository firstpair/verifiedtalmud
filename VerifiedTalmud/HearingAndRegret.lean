import VerifiedTalmud.Catalog

namespace Talmud.HearingAndRegret
open Catalog

/- SOURCE: Nedarim 22b:5–7.
MODELING: Distinguish willingness to hear the petition from the existence of a ground for opening it. Compare Rav Asi's refusal for explicit invocation with Rava's report from Rav Nahman permitting attention even then and accepting regret. Assume other grounds independently suffice. No automatic dissolution follows. -/

def earlier (explicitName : Prop) (regret : Prop) (otherGround : Prop) := ¬explicitName ∧ (regret ∨ otherGround)

def ruling (p : Person) (regret : Prop) (otherGround : Prop) := p=rava ∧ (regret ∨ otherGround)

theorem effectOfAdmittingThePetition (explicitName : Prop) (regret : Prop) (otherGround : Prop) : ruling rava regret otherGround ∧ ¬earlier explicitName regret otherGround ↔ explicitName ∧ (regret ∨ otherGround) := by
  unfold earlier ruling at *
  grind

theorem twoChangesRequired (explicitName : Prop) (regret : Prop) (otherGround : Prop) : ruling rava regret otherGround ∧ ¬earlier explicitName regret otherGround ∧ ¬otherGround ↔ explicitName ∧ regret ∧ ¬otherGround := by
  unfold earlier ruling at *
  grind

end Talmud.HearingAndRegret
