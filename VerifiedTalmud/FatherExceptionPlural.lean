import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 25b:5. Rabbah distinguishes a general exclusion of father from naming the remaining individuals.
MODEL: Assume one father in the group. In the agreed formulation everyone else remains prohibited. In the disputed formulation compare preserving those restrictions to releasing all, without assigning a school.
-/
namespace Talmud.FatherExceptionPlural
open Catalog

def test (v : Person) (i r : Prop) (n x : Nat) := v=«rabbah-b-nachmani» ∧ (0<n ∧ ((i ∧ r) ∧ x=0 ∨ ¬(i ∧ r) ∧ x+1=n))

theorem criterion (n x : Nat) :
    test «rabbah-b-nachmani» False True n x ∧ test «rabbah-b-nachmani» True True n x ↔ n=1 ∧ x=0 := by
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (h : 1<n) (q : test «rabbah-b-nachmani» True False n x) :
    0<x ∧ test «rabbah-b-nachmani» False False n x ∧ ¬test «rabbah-b-nachmani» True True n x := by
  simp [test] at * <;> grind

end Talmud.FatherExceptionPlural
