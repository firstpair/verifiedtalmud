import VerifiedTalmud.Catalog

namespace Talmud.RootedProperty
open Catalog

/- SOURCE: Gittin 22a:10.
MODELING: Compare Rabbi’s mixture account with Shimon ben Gamliel’s local distinction. Status flags mark the presence of components within a sample. -/

def mixed (p : Person) (untithed : Prop) (ordinary : Prop) := p=rabi ∧ untithed ∧ ordinary

def localStatus (p : Person) (grownLiable : Prop) (grownExempt : Prop) (untithed : Prop) (ordinary : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ (untithed ↔ grownLiable) ∧ (ordinary ↔ grownExempt)

theorem separatedGrowth (grownLiable : Prop) (grownExempt : Prop) (untithed : Prop) (ordinary : Prop) : ¬(grownLiable ↔ grownExempt) → localStatus «rabban-shimon-b-gamliel-(ii)» grownLiable grownExempt untithed ordinary → ¬mixed rabi untithed ordinary := by
  unfold mixed localStatus at *
  grind

theorem requiredOverlap (grownLiable : Prop) (grownExempt : Prop) (untithed : Prop) (ordinary : Prop) : mixed rabi untithed ordinary → (localStatus «rabban-shimon-b-gamliel-(ii)» grownLiable grownExempt untithed ordinary ↔ grownLiable ∧ grownExempt) := by
  unfold mixed localStatus at *
  grind

end Talmud.RootedProperty
