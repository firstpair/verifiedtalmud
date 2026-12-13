import VerifiedTalmud.Catalog

namespace Talmud.ScrollChestRopes
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:5:12.
MODELING: Use Abun's report of Huna at the head of the bed. Take ten as a minimum and distinguish the height test from clearance of the ropes. -/

def rule (p : Person) (height : Nat) := p=«rabbi-abun-jerusalem» ∧ 10≤height

theorem minimumLift (height : Nat) (raised : Nat) : rule «rabbi-abun-jerusalem» (height+raised) ↔ 10-height≤raised := by
  unfold rule at *
  grind

theorem exactRepair (height : Nat) (raised : Nat) : height<10 → rule «rabbi-abun-jerusalem» height = False ∧ rule «rabbi-abun-jerusalem» (height+(10-height)) ∧ (raised<10-height → ¬rule «rabbi-abun-jerusalem» (height+raised)) := by
  unfold rule at *
  grind

end Talmud.ScrollChestRopes
