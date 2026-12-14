import VerifiedTalmud.Catalog

namespace Talmud.RemainingCase
open Catalog

/- SOURCE: Makkot 17a:14.
MODELING: Use Shimon’s nonredundancy argument. Each variable marks the need for the current verse for one proposed reading, with alternatives assumed exhaustive. -/

def allocation (p : Person) (walls : Prop) (early : Prop) (later : Prop) := p=«shimon-bar-yochai» ∧ (walls ∨ early ∨ later)

def earlierProofs (walls : Prop) (early : Prop) := ¬walls ∧ ¬early

theorem residualUse (walls : Prop) (early : Prop) (later : Prop) : allocation «shimon-bar-yochai» walls early later → earlierProofs walls early → later := by
  unfold allocation earlierProofs at *
  grind

theorem dependency  : allocation «shimon-bar-yochai» True False False ∧ allocation «shimon-bar-yochai» False True False ∧ ¬allocation «shimon-bar-yochai» False False False := by
  unfold allocation at *
  grind

end Talmud.RemainingCase
