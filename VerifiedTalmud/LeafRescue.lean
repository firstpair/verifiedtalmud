import VerifiedTalmud.Catalog

namespace Talmud.LeafRescue
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:2:5.
MODELING: The discrepancy in Simeon’s rulings is tested against a conditional uniformity principle, suspended for rescue. -/

def reports (p : Person) (leaves : Prop) (rice : Prop) := p=«shimon-bar-yochai» ∧ leaves ∧ ¬rice

def uniform (leaves : Prop) (rice : Prop) (rescue : Prop) := ¬rescue → (leaves ↔ rice)

theorem rescueNecessary (leaves : Prop) (rice : Prop) (rescue : Prop) : reports «shimon-bar-yochai» leaves rice → uniform leaves rice rescue → rescue := by
  unfold reports uniform at *
  grind

theorem costOfOmission (leaves : Prop) (rice : Prop) (rescue : Prop) : ¬rescue → ¬rice → (reports «shimon-bar-yochai» leaves rice ↔ ¬uniform leaves rice rescue) := by
  unfold reports uniform at *
  grind

end Talmud.LeafRescue
