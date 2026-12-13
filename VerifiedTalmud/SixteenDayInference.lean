import VerifiedTalmud.Catalog

namespace Talmud.SixteenDayInference
open Catalog

/- SOURCE: Sanhedrin 13a:8–10.
MODELING: Compare the rejected inference from Yose's mention of sixteen with the stated spring test. Restrict the autumn cases to sixteen through eighteen. No assumption that arbitrary seasonal pairs occur. -/

def reading (p : Person) (spring : Nat) := p=«rabbi-yose-b-chalafta» ∧ 16≤spring

def extrapolation (autumn : Nat) := 16<autumn

def window (autumn : Nat) := 16≤autumn ∧ autumn≤18

theorem falsePositives (autumn : Nat) (spring : Nat) : window autumn → spring<16 → (extrapolation autumn ∧ ¬reading «rabbi-yose-b-chalafta» spring ↔ autumn=17 ∨ autumn=18) := by
  unfold reading extrapolation window at *
  grind

theorem whySixteenDoesNotDecide (spring : Nat) : spring<16 → ¬reading «rabbi-yose-b-chalafta» spring ∧ ¬extrapolation 16 ∧ extrapolation 17 := by
  unfold reading extrapolation at *
  grind

end Talmud.SixteenDayInference
