import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 6:4:7. Samuel explains six voluntary chests by six categories of offerings.
MODEL: Test a strict reading with at least one dedicated chest per category, no sharing, six available. Pool the final five counts and allow an explicit unused remainder. The neighboring animal list says six in Hebrew despite English seven.
-/
namespace Talmud.SixChestAssignment
open Catalog

def test (v : Person) (first rest unused : Nat) := v=«shmuel-(amora)» ∧ 1≤first ∧ 5≤rest ∧ first+rest+unused=6

theorem criterion (f r u : Nat) :
    test «shmuel-(amora)» f r u ↔ f=1 ∧ r=5 ∧ u=0 := by
  simp [test] at * <;> grind

theorem boundary (f r u : Nat) (h : test «shmuel-(amora)» f r u) (a b : Nat) (_k : r=a+b) (_m : 2≤a) (_n : 3≤b) :
    a=2 ∧ b=3 := by
  simp [test] at * <;> grind

end Talmud.SixChestAssignment
