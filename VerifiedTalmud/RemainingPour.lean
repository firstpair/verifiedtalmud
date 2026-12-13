import VerifiedTalmud.Catalog

namespace Talmud.RemainingPour
open Catalog

/- SOURCE: Zevachim 52a:7.
MODELING: Pappa assigns no invalidating effect to omission of pouring remnants. Compare the disputed extraction requirement with a rival explanation treating the remainder as indispensable instead. -/

def remainingPour (p : Person) (requireExtraction : Prop) (omitted : Prop) (missingPour : Prop) := p=«rav-pappa» ∧ ((requireExtraction ∧ omitted) ↔ missingPour)

theorem criterion (omitted : Prop) (missingPour : Prop) : remainingPour «rav-pappa» True omitted missingPour ↔ (omitted ↔ missingPour) := by
  unfold remainingPour at *
  grind

theorem consequence (missingPour : Prop) : ¬remainingPour «rav-pappa» True False missingPour ∧ ¬remainingPour «rav-pappa» False False missingPour ↔ missingPour := by
  unfold remainingPour at *
  grind

end Talmud.RemainingPour
