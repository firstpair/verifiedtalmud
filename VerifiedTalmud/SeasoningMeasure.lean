import VerifiedTalmud.Catalog

namespace Talmud.SeasoningMeasure
open Catalog

/- SOURCE: Shabbat 89b:9.
MODELING: Assume a combinable pair of spices measured in equal seasoning units for one egg. The next page’s qualification is not assumed for every pair. -/

def combined (first : Nat) (second : Nat) (required : Nat) := required≤first+second

def alone (first : Nat) (second : Nat) (required : Nat) := required≤first ∨ required≤second

theorem jointNecessity (first : Nat) (second : Nat) (required : Nat) : combined first second required ∧ ¬alone first second required ↔ first<required ∧ required-first≤second ∧ second<required := by
  unfold combined alone at *
  grind

theorem smallestAddition (first : Nat) (required : Nat) : first<required → combined first (required-first) required ∧ ¬combined first (required-first-1) required := by
  unfold combined at *
  grind

end Talmud.SeasoningMeasure
