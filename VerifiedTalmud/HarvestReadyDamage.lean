import VerifiedTalmud.Catalog

namespace Talmud.HarvestReadyDamage
open Catalog

/- SOURCE: Bava Kamma 59b:5.
MODELING: Contrast Shimon's detached assessment for ripe fruit with valuation as part of land when still dependent. Treat both appraisals as given. -/

def assessment (p : Person) (crop : Nat) (field : Nat) (paid : Nat) (dependent : Prop) := p=«shimon-bar-yochai» ∧ ((dependent ∧ paid=field) ∨ (¬dependent ∧ paid=crop))

theorem whenRipenessMatters (crop : Nat) (field : Nat) (paid : Nat) (dependent : Prop) : assessment «shimon-bar-yochai» crop field paid dependent → ∀ n : Nat, assessment «shimon-bar-yochai» crop field n (¬dependent) → (n≠paid ↔ crop≠field) := by
  unfold assessment at *
  grind

theorem inferringDependency (crop : Nat) (field : Nat) (paid : Nat) (dependent : Prop) : assessment «shimon-bar-yochai» crop field paid dependent → paid<crop → dependent ∧ field<crop ∧ crop-paid=crop-field := by
  unfold assessment at *
  grind

end Talmud.HarvestReadyDamage
