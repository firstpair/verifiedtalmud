import VerifiedTalmud.Catalog

namespace Talmud.WineTasteException
open Catalog

/- SOURCE: Jerusalem Talmud Demai 2:1:8.
MODELING: Represent the usual plurality criterion on two possible origins and the reported taste exception for old versus new wine. Assume no ties in the plurality comparison. -/

def ordinary (left : Nat) (right : Nat) := right<left

def attributed (p : Person) (left : Nat) (right : Nat) (wine : Prop) (tastesLeft : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((wine ∧ tastesLeft) ∨ (¬wine ∧ right<left))

theorem whenTasteMatters (left : Nat) (right : Nat) (wine : Prop) (tastesLeft : Prop) : left≠right → (¬(ordinary left right ↔ attributed «rabbi-yochanan-b-napacha» left right wine tastesLeft) ↔ wine ∧ ((tastesLeft ∧ left<right) ∨ (¬tastesLeft ∧ right<left))) := by
  unfold ordinary attributed at *
  grind

theorem resistanceToDilution (left : Nat) (right : Nat) (wine : Prop) (tastesLeft : Prop) : wine → ∀ n m, attributed «rabbi-yochanan-b-napacha» left right wine tastesLeft ↔ attributed «rabbi-yochanan-b-napacha» (left+n) (right+m) wine tastesLeft := by
  unfold attributed at *
  grind

end Talmud.WineTasteException
