import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 13a:4-7. The exposition expands Abraham’s and Sarah’s respective spheres from one people to the world.
MODEL: Use finite population counts for two possibly different starting groups within one world. Hold membership fixed for this comparison.
-/
namespace Talmud.ExpandedNames
open Catalog

def test (v : Person) (own world gain : Nat) := (v=«abraham» ∨ v=«sarah») ∧ own+gain=world

theorem criterion (a b w x z : Nat) (h : test «abraham» a w x) (k : test «sarah» b w z) :
    (a<b ↔ z<x) ∧ (a=b ↔ x=z) := by
  simp [test,«abraham»,«sarah»] at * <;> grind

theorem boundary (a b w x z : Nat) (h : test «abraham» a w x) (k : test «sarah» b w z) :
    x-z=b-a ∧ z-x=a-b := by
  simp [test,«abraham»,«sarah»] at * <;> grind

end Talmud.ExpandedNames
