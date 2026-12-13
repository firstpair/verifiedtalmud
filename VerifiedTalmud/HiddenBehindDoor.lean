import VerifiedTalmud.Catalog

namespace Talmud.HiddenBehindDoor
open Catalog

/- SOURCE: Temurah 22b:5–6.
MODELING: Yohanan’s example behind the door leaves two readings unresolved. Test absence of any observer against absence of the owner’s sight alone. -/

def hiddenBehindDoor (p : Person) (owner : Prop) (observer : Prop) (narrow : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬owner ∧ (¬narrow ∨ ¬observer))

theorem criterion (owner : Prop) (observer : Prop) : hiddenBehindDoor «rabbi-yochanan-b-napacha» owner observer False ∧ ¬hiddenBehindDoor «rabbi-yochanan-b-napacha» owner observer True ↔ ¬owner ∧ observer := by
  unfold hiddenBehindDoor at *
  grind

theorem consequence (owner : Prop) (observer : Prop) : hiddenBehindDoor «rabbi-yochanan-b-napacha» owner observer False ∧ hiddenBehindDoor «rabbi-yochanan-b-napacha» owner observer True ↔ ¬owner ∧ ¬observer := by
  unfold hiddenBehindDoor at *
  grind

end Talmud.HiddenBehindDoor
