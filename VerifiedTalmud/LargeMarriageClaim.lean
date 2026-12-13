import VerifiedTalmud.Catalog

namespace Talmud.LargeMarriageClaim
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 12:5:4.
MODELING: Large denotes the thousand-denar example and otherwise the standard amounts. Count complete years against an inclusive twenty-five-year endpoint. -/

def special (p : Person) (elapsed : Nat) (large : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (large ∨ elapsed≤25)

def uniform (p : Person) (elapsed : Nat) := p=«rabbi-yochanan-b-napacha» ∧ elapsed≤25

theorem durationalDifference (elapsed : Nat) (large : Prop) : special «rabbi-yehoshua-b-levi» elapsed large ∧ ¬uniform «rabbi-yochanan-b-napacha» elapsed ↔ large ∧ 25<elapsed := by
  unfold special uniform at *
  grind

theorem transitionYear (elapsed : Nat) (large : Prop) : uniform «rabbi-yochanan-b-napacha» elapsed ∧ special «rabbi-yehoshua-b-levi» (elapsed+1) large ∧ ¬uniform «rabbi-yochanan-b-napacha» (elapsed+1) ↔ large ∧ elapsed=25 := by
  unfold special uniform at *
  grind

end Talmud.LargeMarriageClaim
