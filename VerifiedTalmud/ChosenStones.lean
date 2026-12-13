import VerifiedTalmud.Catalog

namespace Talmud.ChosenStones
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 18:1:10.
MODELING: Compare Rabbi’s reported permission after selection and the proposed distinction based on the object’s likeness to a seat. Treat the second factor as a possible extra condition only. -/

def selection (p : Person) (chosen : Prop) (allowed : Prop) := p=rabi ∧ (chosen → allowed)

def qualified (chosen : Prop) (seat : Prop) (allowed : Prop) := chosen ∧ seat → allowed

theorem narrowingThePrecedent (chosen : Prop) (seat : Prop) (allowed : Prop) : qualified chosen seat allowed ∧ ¬selection rabi chosen allowed ↔ chosen ∧ ¬seat ∧ ¬allowed := by
  unfold selection qualified at *
  grind

theorem analogyBoundary (chosen : Prop) (seat : Prop) (allowed : Prop) : seat → (selection rabi chosen allowed ↔ qualified chosen seat allowed) := by
  unfold selection qualified at *
  grind

end Talmud.ChosenStones
