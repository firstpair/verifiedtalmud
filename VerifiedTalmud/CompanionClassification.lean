import VerifiedTalmud.Catalog

namespace Talmud.CompanionClassification
open Catalog

/- SOURCE: Chullin 32a:1–2.
MODELING: Represent only the two outcomes in the cited inadvertent companion case. Primary denotes validity of the heifer, companion validity of the other animal. -/

def natan (p : Person) (primary : Prop) (companion : Prop) := p=«rabbi-natan-habavli» ∧ ¬primary ∧ companion

def rabbis (primary : Prop) (companion : Prop) := primary ∧ ¬companion

theorem invariant (primary : Prop) (companion : Prop) : natan «rabbi-natan-habavli» primary companion ∨ rabbis primary companion ↔ ¬(primary ↔ companion) := by
  unfold natan rabbis at *
  grind

theorem identifyingJudgment (primary : Prop) (companion : Prop) : (natan «rabbi-natan-habavli» primary companion ∨ rabbis primary companion) → (companion ↔ natan «rabbi-natan-habavli» primary companion ∧ ¬rabbis primary companion) := by
  unfold natan rabbis at *
  grind

end Talmud.CompanionClassification
