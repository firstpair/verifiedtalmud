import VerifiedTalmud.Catalog

namespace Talmud.DocumentInAbsence
open Catalog

/- SOURCE: Bava Kamma 112b:8.
MODELING: Compare Rav's allowance to Rabbi Yohanan's presence requirement for authenticating the instrument. Assume otherwise sufficient evidence and no procedural obstacles beyond those shown. -/

def ravView (p : Person) (evidence : Prop) (validated : Prop) := p=rav ∧ (validated ↔ evidence)

def other (p : Person) (evidence : Prop) (presentParty : Prop) (validated : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (validated ↔ evidence ∧ presentParty)

theorem decisiveSetting (evidence : Prop) (presentParty : Prop) (validated : Prop) : ¬(ravView rav evidence validated ↔ other «rabbi-yochanan-b-napacha» evidence presentParty validated) ↔ evidence ∧ ¬presentParty := by
  unfold ravView other at *
  grind

theorem reasonForRejection (evidence : Prop) (presentParty : Prop) (validated : Prop) : ¬validated → (ravView rav evidence validated ∧ other «rabbi-yochanan-b-napacha» evidence presentParty validated ↔ ¬evidence) := by
  unfold ravView other at *
  grind

end Talmud.DocumentInAbsence
