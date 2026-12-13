import VerifiedTalmud.Catalog

namespace Talmud.BedPartitionCheck
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:1:11.
MODELING: Use Rabban Shimon ben Gamliel's outward check and the inference about the inside when wood and stones are absent. Flags denote required checks, not whether a search occurred. -/

def rule (p : Person) (blocked : Prop) (outer : Prop) (inner : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ outer ∧ (blocked → ¬inner) ∧ (¬blocked → inner)

theorem inferringTheObstruction (blocked : Prop) (outer : Prop) (inner : Prop) : rule «rabban-shimon-b-gamliel-(ii)» blocked outer inner → (¬(outer ↔ inner) ↔ blocked) := by
  unfold rule at *
  grind

theorem bothChecksNeeded (outer : Prop) (inner : Prop) : rule «rabban-shimon-b-gamliel-(ii)» True outer inner → rule «rabban-shimon-b-gamliel-(ii)» False outer True ∧ ¬inner := by
  unfold rule at *
  grind

end Talmud.BedPartitionCheck
