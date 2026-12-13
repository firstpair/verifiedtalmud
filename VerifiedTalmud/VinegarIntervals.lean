import VerifiedTalmud.Catalog

namespace Talmud.VinegarIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:8:4.
MODELING: Compare Joshua ben Levi and Johanan for a checked vessel later found sour. Count the final block as three days by symmetry. Require disjoint endpoint blocks. The text also distinguishes vinegar strength. -/

def middle (p : Person) (day : Nat) (total : Nat) := p=«rabbi-yehoshua-b-levi» ∧ 3<day ∧ day+3≤total

def later (p : Person) (day : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ 3<day ∧ day≤total

theorem additionalDoubt (day : Nat) (total : Nat) : 6≤total → (later «rabbi-yochanan-b-napacha» day total ∧ ¬middle «rabbi-yehoshua-b-levi» day total ↔ day≤total ∧ total<day+3) := by
  unfold middle later at *
  grind

theorem firstMiddleDay (total : Nat) : middle «rabbi-yehoshua-b-levi» 4 total ↔ total≥7 := by
  unfold middle at *
  grind

end Talmud.VinegarIntervals
