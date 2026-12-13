import VerifiedTalmud.Catalog

namespace Talmud.UncertainLiquidTransfer
open Catalog

/- SOURCE: Nedarim 19a:5.
MODELING: Use Rabbi Meir's contrast between a doubtful liquid's own classification and transmission. Other source represents an independent impurity of the receiving item. -/

def decision (p : Person) (doubtful : Prop) (selfImpure : Prop) (transfers : Prop) := p=«rabbi-meir» ∧ (doubtful → selfImpure ∧ ¬transfers)

def receiver (transfers : Prop) (otherSource : Prop) := transfers ∨ otherSource

theorem noAutomaticPropagation (doubtful : Prop) (selfImpure : Prop) (transfers : Prop) (otherSource : Prop) : decision «rabbi-meir» doubtful selfImpure transfers → doubtful → selfImpure ∧ (receiver transfers otherSource ↔ otherSource) := by
  unfold decision receiver at *
  grind

theorem counterexampleToAutomaticTransfer (selfImpure : Prop) (transfers : Prop) (otherSource : Prop) : ¬otherSource → (¬(selfImpure → receiver transfers otherSource) ↔ selfImpure ∧ ¬transfers) := by
  unfold receiver at *
  grind

end Talmud.UncertainLiquidTransfer
