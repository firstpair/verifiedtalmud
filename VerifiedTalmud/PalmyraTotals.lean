import VerifiedTalmud.Catalog

namespace Talmud.PalmyraTotals
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:23.
MODELING: Compare only the two traditional counts in Yohanan’s report, not independently established historical figures. -/

def account (p : Person) (first : Nat) (second : Nat) := p=«rabbi-yochanan-b-napacha» ∧ first=80000 ∧ second=8000

theorem relativeScale (first : Nat) (second : Nat) : account «rabbi-yochanan-b-napacha» first second → first+second=11*second := by
  unfold account at *
  grind

theorem equalizingTransfer (first : Nat) (second : Nat) : account «rabbi-yochanan-b-napacha» first second → ∀ d : Nat, (d≤first ∧ first-d=second+d) ↔ d=36000 := by
  unfold account at *
  grind

end Talmud.PalmyraTotals
