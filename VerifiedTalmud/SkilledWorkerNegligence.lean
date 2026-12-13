import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 99b:6-7. Shmuel adds negligence to the damage description to include the unpaid expert.
MODEL: Compare payment liability under the proposed fee limitation and the broader negligence rationale. Hold expertise and damage fixed and use a common amount of loss.
-/
namespace Talmud.SkilledWorkerNegligence
open Catalog

def test (v : Person) (f n : Prop) (d p : Nat) := v=«shmuel-(amora)» ∧ (((f ∨ n) ∧ p=d ∨ ¬(f ∨ n) ∧ p=0))

theorem criterion (f : Prop) (d : Nat) :
    test «shmuel-(amora)» f True d d ∧ ¬test «shmuel-(amora)» f False d d ↔ ¬f ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (d a b : Nat) (h : test «shmuel-(amora)» f False d a) (q : test «shmuel-(amora)» f True d b) :
    a≤b ∧ (¬f → b-a=d) := by
  simp [test] at * <;> grind

end Talmud.SkilledWorkerNegligence
