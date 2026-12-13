import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 26b:20. The ten-zuz ram is read as returning the value misused plus its additional fifth.
MODEL: Use four zuz per sela and interpret the fifth as one fifth of the augmented amount. Generalize to whole-zuz balances p for principal, f for supplement and t for total.
-/
namespace Talmud.RestitutionFifthBalance
open Catalog

def test (p f t : Nat) := p+f=t ∧ 5*f=t

theorem criterion (p f t : Nat) (h : test p f t) :
    p=4*f ∧ (p=2*4 ↔ t=10) := by
  simp [test] at * <;> grind

theorem boundary (p f t x y z : Nat) (q : test p f t) (h : test x y z) :
    test (p+x) (f+y) (t+z) ∧ (t=z ↔ p=x) := by
  simp [test] at * <;> grind

end Talmud.RestitutionFifthBalance
