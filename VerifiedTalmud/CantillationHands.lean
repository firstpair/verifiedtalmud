import VerifiedTalmud.Catalog

namespace Talmud.CantillationHands
open Catalog
set_option autoImplicit false

def grounds (p : Person) (e w t : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ e ∨ p=«rabbi-yehoshua-b-hananyah» ∧ w ∨ p=«rabbi-akiva» ∧ t

theorem sole (e w t : Prop) : (grounds «rabbi-akiva» e w t ∧ ¬grounds «rabbi-yehoshua-b-hananyah» e w t ∧ ¬grounds «rabbi-eliezer-b-hyrcanus» e w t) ↔ t ∧ ¬w ∧ ¬e := by
  have ab : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have ac : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  have bc : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  unfold grounds at *
  grind

theorem same (e w t : Prop) : ((grounds «rabbi-akiva» e w t ↔ grounds «rabbi-yehoshua-b-hananyah» e w t) ∧ (grounds «rabbi-eliezer-b-hyrcanus» e w t ↔ grounds «rabbi-akiva» e w t)) ↔ ((e ∧ w ∧ t) ∨ (¬e ∧ ¬w ∧ ¬t)) := by
  have ab : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  have ac : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  have bc : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  unfold grounds at *
  grind

end Talmud.CantillationHands
