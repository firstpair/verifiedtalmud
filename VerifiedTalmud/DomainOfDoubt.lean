import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 76b:6-9. Rami bar Yeḥezkel reports Shmuel’s burden of proof based on where uncertainty arose.
MODEL: Compare with the money-claim rule when a buyer seeks a refund after payment and a seller seeks payment otherwise. Assume one identified domain.
-/
namespace Talmud.DomainOfDoubt
open Catalog

def test (v : Person) (transfer doubt : Nat) (buyerMustProve : Prop) := v=«shmuel-(amora)» ∧ (buyerMustProve ↔ transfer≤doubt)

theorem criterion (t d : Nat) (b p : Prop) (h : test «shmuel-(amora)» t d b) :
    (b ↔ p) ↔ (p ∧ t≤d) ∨ (¬p ∧ d<t) := by
  simp [test] at * <;> grind

theorem boundary (t d k : Nat) (b c : Prop) (h : test «shmuel-(amora)» t d b) (j : test «shmuel-(amora)» t (d+k) c) :
    (¬b ∧ c) ↔ d<t ∧ t≤d+k := by
  simp [test] at * <;> grind

end Talmud.DomainOfDoubt
