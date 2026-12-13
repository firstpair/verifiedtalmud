import VerifiedTalmud.Catalog

namespace Talmud.BrokenMeasure
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:1:2.
MODELING: Use Johanan’s transmitted olive comparison under the closing restriction to fragments. Use a positive size for any complete object. -/

def measureRule (p : Person) (amount : Nat) (olive : Nat) (whole : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((whole ∧ 0<amount) ∨ (¬whole ∧ olive≤amount))

theorem sizeException (amount : Nat) (olive : Nat) : 0<amount → (measureRule «rabbi-yochanan-b-napacha» amount olive True ∧ ¬measureRule «rabbi-yochanan-b-napacha» amount olive False ↔ amount<olive) := by
  unfold measureRule at *
  grind

theorem boundaryCrossing (amount : Nat) (olive : Nat) (whole : Prop) : 0<olive → 0<amount → (¬measureRule «rabbi-yochanan-b-napacha» amount olive whole ∧ measureRule «rabbi-yochanan-b-napacha» (amount+1) olive whole ↔ ¬whole ∧ amount+1=olive) := by
  unfold measureRule at *
  grind

end Talmud.BrokenMeasure
