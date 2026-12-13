import VerifiedTalmud.Catalog

namespace Talmud.CourtyardAcquisitionTime
open Catalog

/- SOURCE: Chullin 141b:15–18.
MODELING: Compare Rav's preliminary fall criterion with the later eligibility restriction ascribed to Rav. Hold continuous presence fixed and assume majority emergence by the fall. Release marks personal eligibility here. -/

def early (p : Person) (fall : Nat) (tick : Nat) := p=rav ∧ fall≤tick

def revised (p : Person) (fall : Nat) (release : Nat) (tick : Nat) := p=rav ∧ fall≤tick ∧ release≤tick

def interval (emergence : Nat) (fall : Nat) (tick : Nat) := emergence≤tick ∧ tick<fall

theorem newInterval (fall : Nat) (release : Nat) (tick : Nat) : early rav fall tick ∧ ¬revised rav fall release tick ↔ fall≤tick ∧ tick<release := by
  unfold early revised at *
  grind

theorem continuousExclusion (emergence : Nat) (fall : Nat) (release : Nat) (tick : Nat) : emergence≤fall → fall≤release → (interval emergence fall tick ∨ (early rav fall tick ∧ ¬revised rav fall release tick) ↔ emergence≤tick ∧ tick<release) := by
  unfold early revised interval at *
  grind

end Talmud.CourtyardAcquisitionTime
