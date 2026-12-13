import VerifiedTalmud.Catalog

namespace Talmud.PosthumousDoublePortion
open Catalog

/- SOURCE: Niddah 44b:5.
MODELING: The Aramaic accepts all versions from Rava. Use the English expansion to specify the three cases. Restrict to two ordered births, no other children, and track reduction of the extra share only when it exists. -/

def account (p : Person) (firstAlive : Prop) (laterAlive : Prop) (doubled : Prop) (reduced : Prop) := p=rava ∧ (laterAlive → firstAlive) ∧ (doubled ↔ firstAlive) ∧ (reduced ↔ doubled ∧ laterAlive)

theorem missingReductionIsAmbiguous (firstAlive : Prop) (laterAlive : Prop) (doubled : Prop) (reduced : Prop) : account rava firstAlive laterAlive doubled reduced → (¬reduced ↔ ¬firstAlive ∨ (doubled ∧ ¬laterAlive)) := by
  unfold account at *
  grind

theorem impossibleFourthPattern (firstAlive : Prop) (laterAlive : Prop) (doubled : Prop) (reduced : Prop) : account rava firstAlive laterAlive doubled reduced → reduced → firstAlive ∧ laterAlive := by
  unfold account at *
  grind

end Talmud.PosthumousDoublePortion
