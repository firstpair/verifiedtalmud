import VerifiedTalmud.Catalog

namespace Talmud.TastingLimit
open Catalog

/- SOURCE: Berakhot 14a:7–10.
MODELING: Use common volume units and an inclusive quarter-log as the reported tasting extent. Separate the two proposed objects of the fast. Do not infer a ruling on larger quantities. -/

def extent (amount : Nat) (logSize : Nat) := 4*amount≤logSize

def intake (amount : Nat) (logSize : Nat) (food : Prop) := ¬food ∧ 4*amount≤logSize

def enjoyment (amount : Nat) (logSize : Nat) (benefit : Prop) := ¬benefit ∧ 4*amount≤logSize

theorem whyTastingMatters (amount : Nat) (logSize : Nat) (food : Prop) (benefit : Prop) : intake amount logSize food ∧ ¬enjoyment amount logSize benefit ↔ extent amount logSize ∧ ¬food ∧ benefit := by
  unfold extent intake enjoyment at *
  grind

theorem largestWholeMeasure (amount : Nat) (logSize : Nat) (food : Prop) : intake amount logSize food → (¬intake (amount+1) logSize food ↔ logSize-4*amount<4) := by
  unfold intake at *
  grind

end Talmud.TastingLimit
