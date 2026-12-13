import VerifiedTalmud.Catalog

namespace Talmud.UnequalHandfuls
open Catalog

/- SOURCE: Yoma 49a:16–17.
MODELING: Huna son of Joshua counters Pappa by requiring the second handful to match the first. Measure both amounts in the same discrete units. Inequality is a premise, not an empirical theorem. -/

def unequalHandfuls (p : Person) (first : Nat) (second : Nat) (repeatNeeded : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (repeatNeeded ∧ (second<first ∨ first<second))

theorem criterion (first : Nat) (second : Nat) (repeatNeeded : Prop) (h : repeatNeeded) : unequalHandfuls «rav-huna-b-r-yehoshua» first second repeatNeeded ↔ first-second+ (second-first)>0 := by
  unfold unequalHandfuls at *
  grind

theorem consequence (first : Nat) (second : Nat) (repeatNeeded : Prop) : unequalHandfuls «rav-huna-b-r-yehoshua» (2*first) (2*second) repeatNeeded ↔ unequalHandfuls «rav-huna-b-r-yehoshua» first second repeatNeeded := by
  unfold unequalHandfuls at *
  grind

end Talmud.UnequalHandfuls
