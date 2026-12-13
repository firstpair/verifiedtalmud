import VerifiedTalmud.Catalog

namespace Talmud.TextualAllocation
open Catalog

/- SOURCE: Zevachim 36a:4–6.
MODELING: Track the cited exegetical allocations for the shared time restriction. Each bit means its textual support has been granted, without presuming these are the only possible proofs. -/

def animals (basic : Prop) (exchange : Prop) (sin : Prop) (peace : Prop) := basic ∧ exchange ∧ sin ∧ peace

def extensions (exchange : Prop) (sin : Prop) (peace : Prop) (bread : Prop) := exchange ∧ sin ∧ peace ∧ bread

theorem coverageDifference (basic : Prop) (exchange : Prop) (sin : Prop) (peace : Prop) (bread : Prop) : exchange → sin → peace → (¬(animals basic exchange sin peace ↔ extensions exchange sin peace bread) ↔ ¬(basic ↔ bread)) := by
  unfold animals extensions at *
  grind

theorem independentBreadTerm (basic : Prop) (exchange : Prop) (sin : Prop) (peace : Prop) (bread : Prop) : animals basic exchange sin peace → (¬extensions exchange sin peace bread ↔ ¬bread) := by
  unfold animals extensions at *
  grind

end Talmud.TextualAllocation
