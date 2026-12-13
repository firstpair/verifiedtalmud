import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 148b:4-5. Hillel requires valuing a loaf because the grain price may rise and the discussion distinguishes fixed local prices.
MODEL: Compare like-for-like return with repayment of the original value. A fixed price is modeled as equal at both dates. Track the possible excess alone, not permissibility of a particular transaction.
-/
namespace Talmud.LoafLoanValuation
open Catalog

def test (v : Person) (f : Prop) (a b : Nat) := v=«hillel» ∧ ((f → a=b) ∧ b≤a)

theorem criterion (a b : Nat) :
    test «hillel» False a b ∧ ¬test «hillel» True a b ↔ b<a := by
  simp [test] at * <;> grind

theorem boundary (a b k : Nat) (h : a≤b) (q : k≤b) :
    test «hillel» False a (b-k) ↔ b-a≤k ∧ b=a+(b-a) ∧ b=b-k+k := by
  simp [test] at * <;> grind

end Talmud.LoafLoanValuation
