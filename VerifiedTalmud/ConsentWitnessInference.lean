import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 87b:16-17. The Gemara infers single-witness credibility by distinguishing court-authorized remarriage from reliance on witnesses.
MODEL: Restrict to the two evidentiary routes in the inference, one witness with consent and a pair without. Let s permit reliance on one, c require court consent and n count witnesses.
-/
namespace Talmud.ConsentWitnessInference
open Catalog

def test (s c : Prop) (n : Nat) := (c ∧ s ∧ n=1) ∨ (¬c ∧ n=2)

theorem criterion (s c : Prop) (n : Nat) (q : test s c n) :
    (c ↔ n<2) ∧ (¬s → n=2) := by
  simp [test] at * <;> grind

theorem boundary (s n : Prop) (x y : Nat) (a : test s n x) (b : test s (¬n) y) :
    s ∧ x+y=3 ∧ x≠y := by
  simp [test] at * <;> grind

end Talmud.ConsentWitnessInference
