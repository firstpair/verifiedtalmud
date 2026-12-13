import VerifiedTalmud.Catalog

namespace Talmud.DoubleObservance
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:9:3.
MODELING: Count paired observances in Johanan’s examples. Credit counts acts recognized for comparison, not an amount of reward. -/

def account (p : Person) (pairs : Nat) (performed : Nat) (credited : Nat) := p=«rabbi-yochanan-b-napacha» ∧ performed=2*pairs ∧ credited=pairs

theorem excess (pairs : Nat) (performed : Nat) (credited : Nat) : account «rabbi-yochanan-b-napacha» pairs performed credited → performed-credited=credited := by
  unfold account at *
  grind

theorem twoExamples (pairs : Nat) (performed : Nat) (credited : Nat) : account «rabbi-yochanan-b-napacha» pairs performed credited → pairs=2 → performed=4 ∧ credited=2 := by
  unfold account at *
  grind

end Talmud.DoubleObservance
