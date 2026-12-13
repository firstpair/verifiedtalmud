import VerifiedTalmud.Catalog

namespace Talmud.ThresholdInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:1:22–24.
MODELING: Ben Azzai treats passage through the intermediate space as interrupting liability even for one movement. Compare the inference from the rule of depositing food on the threshold. Hold a complete outward crossing fixed when applying the two tests. -/

def deduction (crossing : Prop) (single : Prop) (liable : Prop) := crossing → (liable ↔ single)

def interruption (p : Person) (crossing : Prop) (liable : Prop) := p=«shimon-b-azzai» ∧ (crossing → ¬liable)

theorem compatibility (crossing : Prop) (single : Prop) (liable : Prop) : deduction crossing single liable → (interruption «shimon-b-azzai» crossing liable ↔ ¬(crossing ∧ single)) := by
  unfold deduction interruption at *
  grind

theorem whenDisputed (crossing : Prop) (single : Prop) (liable : Prop) : crossing → single → ((deduction crossing single liable ∨ interruption «shimon-b-azzai» crossing liable) ∧ ¬(deduction crossing single liable ∧ interruption «shimon-b-azzai» crossing liable)) := by
  unfold deduction interruption at *
  grind

end Talmud.ThresholdInterruption
