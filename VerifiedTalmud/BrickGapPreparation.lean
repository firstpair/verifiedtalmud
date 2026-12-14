import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 50b:16. Shmuel distinguishes repeated insertion and prior withdrawal in a brick gap.
MODEL: Represent the narrative’s preparation sequence by successive actions on the stored object, with a cutoff before Sabbath. No claims about other storage settings.
-/
namespace Talmud.BrickGapPreparation
open Catalog

def test (v : Person) (i r j s : Nat) := v=«shmuel-(amora)» ∧ (i<r ∧ r<j ∧ j<s)

theorem criterion (i r j s : Nat) (q : test «shmuel-(amora)» i r j s) :
    3≤s-i ∧ (s-i=3 ↔ r=i+1 ∧ j=i+2 ∧ s=i+3) := by
  simp [test] at * <;> grind

theorem boundary (i r j s x : Nat) (q : test «shmuel-(amora)» i r j s) :
    test «shmuel-(amora)» i (r+x) (j+x) s ↔ x<s-j := by
  simp [test] at * <;> grind

end Talmud.BrickGapPreparation
