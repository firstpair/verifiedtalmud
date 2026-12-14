import VerifiedTalmud.Catalog

namespace Talmud.CompetingAnalogues
open Catalog

/- SOURCE: Chullin 85a:10–12.
MODELING: Test only whether an act counts under the analogies. Fitness is the additional condition in Shimon’s derivation. -/

def meir (p : Person) (performed : Prop) := p=«rabbi-meir» ∧ performed

def shimon (p : Person) (performed : Prop) (fit : Prop) := p=«shimon-bar-yochai» ∧ performed ∧ fit

theorem properInclusion (performed : Prop) (fit : Prop) : (shimon «shimon-bar-yochai» performed fit → meir «rabbi-meir» performed) ∧ (meir «rabbi-meir» True ∧ ¬shimon «shimon-bar-yochai» True False) := by
  unfold meir shimon at *
  grind

theorem changingQualification (performed : Prop) (fit : Prop) : ¬(shimon «shimon-bar-yochai» performed fit ↔ shimon «shimon-bar-yochai» performed (¬fit)) ↔ meir «rabbi-meir» performed := by
  unfold meir shimon at *
  grind

end Talmud.CompetingAnalogues
