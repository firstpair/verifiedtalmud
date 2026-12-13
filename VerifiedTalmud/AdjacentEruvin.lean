import VerifiedTalmud.Catalog

namespace Talmud.AdjacentEruvin
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:7:1.
MODELING: Use zero for the town and one and two for east and west. Compare Eliezer’s expressly listed changes with the sages’ uniform advance plans, excluding a subsequently eaten eruv. -/

def changes (p : Person) (first : Nat) (second : Nat) := p=Person.eliezer ∧ first≤2 ∧ second≤2 ∧ first≠second

def uniform (first : Nat) (second : Nat) := first≤2 ∧ first=second

theorem exhaustion (first : Nat) (second : Nat) : changes Person.eliezer first second ∨ uniform first second ↔ first≤2 ∧ second≤2 := by
  unfold changes uniform at *
  grind

theorem oppositeDirections (first : Nat) (second : Nat) : first>0 → second>0 → (changes Person.eliezer first second ↔ first+second=3) := by
  unfold changes at *
  grind

end Talmud.AdjacentEruvin
