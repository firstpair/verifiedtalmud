import VerifiedTalmud.Catalog

namespace Talmud.CourtyardTrust
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:1:14.
MODELING: Compare the joint matzah preparation criterion for Samaritans with Rabbi Yose's restriction to houses. Limit to either a house or a court. -/

def baking (sharedBaking : Prop) := sharedBaking

def qualified (sharedBaking : Prop) (house : Prop) (courtyard : Prop) := sharedBaking ∧ house ∧ ¬courtyard

theorem courtException (sharedBaking : Prop) (house : Prop) (courtyard : Prop) : ¬(house ↔ courtyard) → (¬(baking sharedBaking ↔ qualified sharedBaking house courtyard) ↔ sharedBaking ∧ courtyard) := by
  unfold baking qualified at *
  grind

theorem whenBothRefuse (sharedBaking : Prop) (house : Prop) (courtyard : Prop) : ¬baking sharedBaking ∧ ¬qualified sharedBaking house courtyard ↔ ¬sharedBaking := by
  unfold baking qualified at *
  grind

end Talmud.CourtyardTrust
