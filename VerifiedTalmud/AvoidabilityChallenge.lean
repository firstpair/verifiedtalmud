import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 6b:9-10. Rabba invokes Rabbi Shimon on unintended effects. Abaye raises inevitability and Rabba adduces experts as counterexamples.
MODEL: Test the proposed permission over a fixed group. A counterexample refutes global inevitability without establishing every individual’s skill.
-/
namespace Talmud.AvoidabilityChallenge
open Catalog

def test (v : Person) (intended a b : Prop) := (v=«rabbah-b-nachmani» ∨ v=«shimon-bar-yochai») ∧ ¬intended ∧ ¬(a ∧ b)

theorem criterion (i a b : Prop) :
    test «rabbah-b-nachmani» i a b ∧ ¬test «shimon-bar-yochai» i a a ↔ ¬i ∧ a ∧ ¬b := by
  simp [test,«rabbah-b-nachmani»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (i a : Prop) :
    (∀ b : Prop, test «rabbah-b-nachmani» i a b ↔ test «shimon-bar-yochai» i a a) ↔ i ∨ ¬a := by
  constructor
  · intro h
    have k := h False
    simp [test] at k <;> grind
  · intro h b
    simp [test] <;> grind

end Talmud.AvoidabilityChallenge
