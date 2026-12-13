import VerifiedTalmud.Catalog

namespace Talmud.SeparateCountsReading
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:5:8.
MODELING: Use the count for distinct covered actions in Johanan’s answer, contrasting the proposed grouping as one in a nonempty case. -/

def separate (p : Person) (acts : Nat) (counts : Nat) := p=«rabbi-yochanan-b-napacha» ∧ counts=acts

def grouped (acts : Nat) (counts : Nat) := acts>0 ∧ counts=1

theorem agreementDomain (acts : Nat) (counts : Nat) : separate «rabbi-yochanan-b-napacha» acts counts → 0<acts → (grouped acts counts ↔ acts=1) := by
  unfold separate grouped at *
  grind

theorem collapseCost (acts : Nat) (counts : Nat) : separate «rabbi-yochanan-b-napacha» acts counts → 0<acts → counts-1+1=acts ∧ (0<counts-1 ↔ 2≤acts) := by
  unfold separate at *
  grind

end Talmud.SeparateCountsReading
