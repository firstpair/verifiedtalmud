import VerifiedTalmud.Catalog

namespace Talmud.ScarcityAndOlives
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:1:6–7.
MODELING: Compare Yose's olive exclusion as a blanket reading and as temporally restricted by the report about scarcity. Hold other exceptions outside the domain, with marked trees excluded for this comparison. -/

def blanket (p : Person) (marked : Prop) := p=«rabbi-yose-b-chalafta» ∧ ¬marked

def limited (scarce : Prop) (marked : Prop) := scarce ∧ ¬marked

theorem scopeOfChange (scarce : Prop) (marked : Prop) : blanket «rabbi-yose-b-chalafta» marked ∧ ¬limited scarce marked ↔ ¬marked ∧ ¬scarce := by
  unfold blanket limited at *
  grind

theorem timeDependence (marked : Prop) : ¬(limited True marked ↔ limited False marked) ↔ blanket «rabbi-yose-b-chalafta» marked := by
  unfold blanket limited at *
  grind

end Talmud.ScarcityAndOlives
