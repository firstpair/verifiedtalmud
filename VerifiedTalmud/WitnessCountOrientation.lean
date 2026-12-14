import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 160b:6-7. Rami bar Yehezkel assigns two witnesses to the ordinary document and three to the tied form, with reversal challenged by complexity.
MODEL: Treat two and three as competing required counts and apply the proposed strict ordering to the minima only.
-/
namespace Talmud.WitnessCountOrientation
open Catalog

def test (v : Person) (o t : Nat) := v=«rami-b-yechezkel» ∧ (((o=2 ∧ t=3) ∨ (o=3 ∧ t=2)) ∧ o<t)

theorem criterion (o t : Nat) :
    test «rami-b-yechezkel» o t ↔ o+t=5 ∧ t=o+1 := by
  simp [test] at * <;> grind

theorem boundary (o t n : Nat) (q : test «rami-b-yechezkel» o t) :
    o≤n ∧ n<t ↔ n=2 := by
  simp [test] at * <;> grind

end Talmud.WitnessCountOrientation
