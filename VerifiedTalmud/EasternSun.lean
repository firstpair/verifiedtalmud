import VerifiedTalmud.Catalog

namespace Talmud.EasternSun
open Catalog

/- SOURCE: Makkot 10a:15.
MODELING: Distinguish Rabbi Simlai's imperative and retrospective versions about Moses. Count explicit retrospective credit, not compliance inferred from the instruction. -/

def versions (p : Person) (directive : Prop) (completed : Prop) (credit : Prop) := p=«rabbi-simlai» ∧ ((directive ∧ ¬credit) ∨ (¬directive ∧ credit ∧ completed))

theorem independentCompletion (directive : Prop) (completed : Prop) (credit : Prop) : completed → (versions «rabbi-simlai» directive completed credit ↔ (credit ↔ ¬directive)) := by
  unfold versions at *
  grind

theorem missingEvidence (directive : Prop) (completed : Prop) (credit : Prop) : ¬completed → (versions «rabbi-simlai» directive completed credit ↔ directive ∧ ¬credit) := by
  unfold versions at *
  grind

end Talmud.EasternSun
