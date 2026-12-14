import VerifiedTalmud.Catalog

namespace Talmud.NovelPair
open Catalog

/- SOURCE: Pesachim 44b:8–10.
MODELING: Consider Akiva’s initial proposed transfer of a taste prohibition. Mixture means permitted separately and forbidden together. Parallel means another source shares that feature. This tests only one suggested novelty. -/

def analogy (p : Person) (taste : Prop) (transfer : Prop) := p=Person.akiva ∧ (taste → transfer)

def novel (mixture : Prop) (parallel : Prop) := mixture ∧ ¬parallel

theorem failedExclusion (taste : Prop) (transfer : Prop) (mixture : Prop) (parallel : Prop) : parallel → taste → ¬transfer → ¬novel mixture parallel ∧ ¬analogy Person.akiva taste transfer := by
  unfold analogy novel at *
  grind

theorem independentAssumption  : ¬novel True True ∧ analogy Person.akiva True True ∧ ¬analogy Person.akiva True False := by
  unfold analogy novel at *
  grind

end Talmud.NovelPair
