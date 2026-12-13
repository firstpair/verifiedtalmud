import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 100a:15-16. Rav Dimi answers Abaye with the western teaching assigning 310 worlds to each righteous person from the value of yesh.
MODEL: Use ten for yod and three hundred for shin. Aggregate symbolic allocations over a finite set without treating the homily as physical geography.
-/
namespace Talmud.WorldsPerRecipient
open Catalog

def test (v : Person) (n x : Nat) := v=«rav-dimi» ∧ (x=n*(10+300))

theorem criterion (n m x z : Nat) (h : test «rav-dimi» n x) (q : test «rav-dimi» m z) :
    test «rav-dimi» (n+m) (x+z) ∧ (x=z ↔ n=m) := by
  simp [test] at * <;> grind

theorem boundary (n x r : Nat) (h : test «rav-dimi» n x) (q : 0<r) (k : r<310) :
    ¬∃ m : Nat, test «rav-dimi» m (x+r) := by
  simp [test] at * <;> omega

end Talmud.WorldsPerRecipient
