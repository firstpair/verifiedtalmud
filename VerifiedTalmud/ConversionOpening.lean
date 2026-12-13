import VerifiedTalmud.Catalog

namespace Talmud.ConversionOpening
open Catalog

/- SOURCE: Bekhorot 46a:8–9.
MODELING: In Yose the Galilean’s reading, compare a prior birth before conversion with a first qualifying opening afterward. Assume no earlier qualifying birth and no prior sons of the father. -/

def conversionOpening (p : Person) (previous : Prop) (priorQualifies : Prop) := p=«rabbi-yose-hagelili» ∧ (¬(previous ∧ priorQualifies))

theorem criterion (previous : Prop) (priorQualifies : Prop) : conversionOpening «rabbi-yose-hagelili» previous priorQualifies ∧ previous ↔ previous ∧ ¬priorQualifies := by
  unfold conversionOpening at *
  grind

theorem consequence (previous : Prop) : conversionOpening «rabbi-yose-hagelili» previous False ∧ ¬conversionOpening «rabbi-yose-hagelili» previous True ↔ previous := by
  unfold conversionOpening at *
  grind

end Talmud.ConversionOpening
