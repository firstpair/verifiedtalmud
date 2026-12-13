import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:4:1-2. Rabbi Eleazar transmits the criterion of two or most of two before completion by another.
MODEL: Use equally scaled integer measures and a strict majority in each, not a pooled majority.
-/
namespace Talmud.DoubleMajority
open Catalog

def test (v : Person) (n a b : Nat) := v=«rabbi-elazar-b-pedat» ∧ n<2*a ∧ n<2*b

theorem sum (n a b : Nat) (h : test «rabbi-elazar-b-pedat» n a b) :
    n<a+b := by
  simp [test] at * <;> omega

theorem counter (n : Nat) (h : 1<n) :
    n<n+1 ∧ ¬test «rabbi-elazar-b-pedat» n n 1 := by
  simp [test] at * <;> omega

end Talmud.DoubleMajority
