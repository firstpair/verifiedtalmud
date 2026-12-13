import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 42a:7-8. Rav Pappa distinguishes credibility over the debtor from credibility over witnesses, and two from three.
MODEL: Treat the debtor alone as rank one. The explicit two-witness language has rank two. Model the limits of the stipulation as argued here without adjudicating other rules of testimony.
-/
namespace Talmud.CreditorStipulationScope
open Catalog

def test (v : Person) (k n : Nat) := v=«rav-pappa» ∧ (1≤k ∧ k≤2 ∧ k<n)

theorem criterion (k n : Nat) (h : test «rav-pappa» k n) (q : ¬test «rav-pappa» k (n-1)) :
    n=k+1 ∧ (n=2 ∨ n=3) := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test «rav-pappa» 1 n ∧ ¬test «rav-pappa» 2 n ↔ n=2 := by
  simp [test] at * <;> grind

end Talmud.CreditorStipulationScope
