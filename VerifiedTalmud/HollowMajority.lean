import VerifiedTalmud.Catalog

namespace Talmud.HollowMajority
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 11:2:3.
MODELING: Read four as the combined minimum in Johanan’s criterion. Compare Zeira’s stronger possibility without settling it. -/

def combined (p : Person) (left : Nat) (right : Nat) (gap : Nat) := p=«rabbi-yochanan-b-napacha» ∧ left+right+gap≥4 ∧ left+right>gap

def eachSide (left : Nat) (right : Nat) (gap : Nat) := left>gap ∧ right>gap

theorem evenDivision (left : Nat) (right : Nat) (gap : Nat) : combined «rabbi-yochanan-b-napacha» left right gap → left+right+gap=4 → gap≤1 := by
  unfold combined at *
  grind

theorem splitWitness (gap : Nat) : 2≤gap → combined «rabbi-yochanan-b-napacha» gap gap gap ∧ ¬eachSide gap gap gap := by
  unfold combined eachSide at *
  grind

end Talmud.HollowMajority
