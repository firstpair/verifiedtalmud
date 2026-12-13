import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 30b:10. Rav Pappa’s question about a minority is left unresolved.
MODEL: Represent the scope of the inquiry alone. Split the total n into a positive minority x and a strictly larger remainder. Both proposed outcomes remain undecided in this model.
-/
namespace Talmud.MinorityQuestionLimit
open Catalog

def test (v : Person) (n x : Nat) := v=«rav-pappa» ∧ (0<x ∧ x<n-x)

theorem criterion (n x : Nat) (h : test «rav-pappa» n x) :
    3≤n ∧ 2*x<n ∧ ¬test «rav-pappa» n (n-x) := by
  simp [test] at * <;> grind

theorem boundary (n x : Nat) (h : test «rav-pappa» n x) :
    ¬test «rav-pappa» n (x+1) ↔ n=2*x+1 ∨ n=2*x+2 := by
  simp [test] at * <;> grind

end Talmud.MinorityQuestionLimit
