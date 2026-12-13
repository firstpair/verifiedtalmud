import VerifiedTalmud.Catalog

namespace Talmud.ThreeRestraints
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:9:4–5.
MODELING: Compare the three prior acts in Samuel bar Isaac’s exposition with Zeira’s no-reversion qualification, without turning the metaphor into an absolute promise. -/

def base (p : Person) (acts : Nat) := p=«rabbi-shmuel-b-yitzhak» ∧ acts≥3

def qualified (p : Person) (acts : Nat) (returns : Prop) := p=«rav-zera» ∧ acts≥3 ∧ ¬returns

theorem lostInference (acts : Nat) (returns : Prop) : base «rabbi-shmuel-b-yitzhak» acts ∧ ¬qualified «rav-zera» acts returns ↔ acts≥3 ∧ returns := by
  unfold base qualified at *
  grind

theorem firstOpportunity (acts : Nat) (returns : Prop) : ¬qualified «rav-zera» acts returns ∧ qualified «rav-zera» (acts+1) returns ↔ acts=2 ∧ ¬returns := by
  unfold qualified at *
  grind

end Talmud.ThreeRestraints
