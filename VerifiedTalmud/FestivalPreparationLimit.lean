import VerifiedTalmud.Catalog

namespace Talmud.FestivalPreparationLimit
open Catalog

/- SOURCE: Megillah 7b:10–15.
MODELING: Compare direct food labor with Yehuda's qualified extension to facilitating acts. Hold intended beneficiaries fixed. -/

def base (food : Prop) := food

def extended (p : Person) (food : Prop) (preparation : Prop) (possibleEarlier : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (food ∨ (preparation ∧ ¬possibleEarlier))

theorem discriminatingCase (food : Prop) (preparation : Prop) (possibleEarlier : Prop) : ¬(base food ↔ extended «rabbi-yehudah-b-ilai» food preparation possibleEarlier) ↔ ¬food ∧ preparation ∧ ¬possibleEarlier := by
  unfold base extended at *
  grind

theorem effectOfScheduling (food : Prop) (preparation : Prop) : ¬(extended «rabbi-yehudah-b-ilai» food preparation True ↔ extended «rabbi-yehudah-b-ilai» food preparation False) ↔ preparation ∧ ¬food := by
  unfold extended at *
  grind

end Talmud.FestivalPreparationLimit
