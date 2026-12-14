import VerifiedTalmud.Catalog

namespace Talmud.FitnessAnalogy
open Catalog

/- SOURCE: Zevachim 36b:10–12.
MODELING: Rava’s example defeats edibility as a necessary condition. Model parallel as a separate assumption of equal treatment of the target and exemplar. -/

def precedent (p : Person) (edible : Prop) (liable : Prop) := p=rava ∧ ¬edible ∧ liable

def link (liable : Prop) (parallel : Prop) (second : Prop) := parallel → (liable ↔ second)

theorem counterexample (edible : Prop) (liable : Prop) : precedent rava edible liable → ¬(liable → edible) := by
  unfold precedent at *
  grind

theorem inferenceLimit (edible : Prop) (liable : Prop) (parallel : Prop) (second : Prop) : precedent rava edible liable → link liable parallel second → (¬second → ¬parallel) ∧ link liable False False := by
  unfold precedent link at *
  grind

end Talmud.FitnessAnalogy
