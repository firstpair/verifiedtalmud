import VerifiedTalmud.Catalog

namespace Talmud.TownMajorityDoubt
open Catalog

/- SOURCE: Jerusalem Talmud Demai 1:1:6.
MODELING: With the preservation question open, distinguish known majorities from the joint uncertainty disputed by Rabbi Yohanan and Reish Lakish. Local counts Israelites. Unknown is epistemic and need not mean equal. -/

def liable (israelites : Nat) (others : Nat) (preservationUnknown : Prop) (majorityKnown : Prop) := preservationUnknown ∧ majorityKnown ∧ israelites<others

def exempt (israelites : Nat) (others : Nat) (preservationUnknown : Prop) (majorityKnown : Prop) := preservationUnknown ∧ majorityKnown ∧ others<israelites

def dispute (p : Person) (preservationUnknown : Prop) (majorityKnown : Prop) := p=«rabbi-yochanan-b-napacha» ∧ preservationUnknown ∧ ¬majorityKnown

theorem exhaustingUnequalCases (israelites : Nat) (others : Nat) (preservationUnknown : Prop) (majorityKnown : Prop) : preservationUnknown → israelites≠others → (¬(liable israelites others preservationUnknown majorityKnown ∨ exempt israelites others preservationUnknown majorityKnown) ↔ dispute «rabbi-yochanan-b-napacha» preservationUnknown majorityKnown) := by
  unfold liable exempt dispute at *
  grind

theorem recoveredMajority (israelites : Nat) (others : Nat) (preservationUnknown : Prop) (majorityKnown : Prop) : majorityKnown → preservationUnknown → israelites≠others → ¬liable israelites others preservationUnknown majorityKnown → others<israelites ∧ exempt israelites others preservationUnknown majorityKnown ∧ ¬dispute «rabbi-yochanan-b-napacha» preservationUnknown majorityKnown := by
  unfold liable exempt dispute at *
  grind

end Talmud.TownMajorityDoubt
