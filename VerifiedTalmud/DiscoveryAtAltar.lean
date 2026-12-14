import VerifiedTalmud.Catalog

namespace Talmud.DiscoveryAtAltar
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:7.
MODELING: Keep the dilemma transmitted by Jacob ben Zavdi open. Distinguish treating the discovery as death from treating sentencing as having occurred without a High Priest. -/

def dilemma (p : Person) (death : Prop) (absence : Prop) (release : Prop) := p=«rabbi-yaakov-b-zavdi» ∧ (death ∨ absence) ∧ (death → release) ∧ (absence → ¬release)

theorem branchesExclude (death : Prop) (absence : Prop) (release : Prop) : dilemma «rabbi-yaakov-b-zavdi» death absence release → ¬(death ∧ absence) := by
  unfold dilemma at *
  grind

theorem whatAVerdictWouldDecide (death : Prop) (absence : Prop) (release : Prop) : dilemma «rabbi-yaakov-b-zavdi» death absence release → (release ↔ death ∧ ¬absence) := by
  unfold dilemma at *
  grind

end Talmud.DiscoveryAtAltar
