import VerifiedTalmud.Catalog

namespace Talmud.FitnessPrerequisite
open Catalog

/- SOURCE: Temurah 17b:1.
MODELING: Shmuel’s proposed interpretation treats fitness as necessary for inherent sanctity. Compare an unrestricted inference from designation without asserting it as the conclusion. -/

def proposed (p : Person) (fit : Prop) (inherent : Prop) := p=«shmuel-(amora)» ∧ (inherent → fit)

def automatic (inherent : Prop) (designation : Prop) := designation → inherent

theorem collision (fit : Prop) (inherent : Prop) (designation : Prop) : designation → ¬fit → ¬(proposed «shmuel-(amora)» fit inherent ∧ automatic inherent designation) := by
  unfold proposed automatic at *
  grind

theorem noConverse (fit : Prop) : fit → proposed «shmuel-(amora)» fit False ∧ proposed «shmuel-(amora)» fit True := by
  unfold proposed at *
  grind

end Talmud.FitnessPrerequisite
