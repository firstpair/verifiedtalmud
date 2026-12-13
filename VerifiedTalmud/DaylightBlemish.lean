import VerifiedTalmud.Catalog

namespace Talmud.DaylightBlemish
open Catalog

/- SOURCE: Beitzah 27a:7.
MODELING: Shimon’s rule as quoted in the comparison to a collective teaching. It states a necessary condition only. -/

def criterion (p : Person) (visible : Prop) (prepared : Prop) := p=«shimon-bar-yochai» ∧ (¬visible → ¬prepared)

theorem reverseExclusion (visible : Prop) (prepared : Prop) : criterion «shimon-bar-yochai» visible prepared → prepared → visible := by
  unfold criterion at *
  grind

theorem extraPremise (visible : Prop) (prepared : Prop) : criterion «shimon-bar-yochai» visible prepared ∧ ¬(visible ↔ prepared) ↔ visible ∧ ¬prepared := by
  unfold criterion at *
  grind

end Talmud.DaylightBlemish
