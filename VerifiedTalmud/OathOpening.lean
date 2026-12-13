import VerifiedTalmud.Catalog

namespace Talmud.OathOpening
open Catalog

/- SOURCE: Nedarim 28a:10–13.
MODELING: Compare Huna’s discussion of the two proposed inferences from an initiation ban with the stricter school constraints. Exclude Ashi’s distinct dissolution reading. -/

def literal (p : Person) (initiative : Prop) (oath : Prop) (permitted : Prop) := p=«rav-huna» ∧ (initiative ∧ oath → ¬permitted)

def strictCase (initiative : Prop) (oath : Prop) (permitted : Prop) := (initiative ∨ oath) → ¬permitted

theorem inferenceHazard (initiative : Prop) (oath : Prop) (permitted : Prop) : literal «rav-huna» initiative oath permitted ∧ ¬strictCase initiative oath permitted ↔ permitted ∧ ¬(initiative ↔ oath) := by
  unfold literal strictCase at *
  grind

theorem compelledAnswer (initiative : Prop) (oath : Prop) (permitted : Prop) : ¬initiative → oath → literal «rav-huna» initiative oath permitted ∧ (strictCase initiative oath permitted ↔ ¬permitted) := by
  unfold literal strictCase at *
  grind

end Talmud.OathOpening
