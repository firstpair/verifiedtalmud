import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 138b:8-9. The first transmission allows writing without verification under Rabbi Meir and demands proof at collection. Rav Huna reports a reversal.
MODEL: Compare the two viable safeguards as alternative requirements on proof timing, not an attribution decision.
-/
namespace Talmud.VerificationStage
open Catalog

def test (v : Person) (firstVersion known laterProof : Prop) := v=«rabbi-meir» ∧ ((firstVersion ∧ laterProof) ∨ (¬firstVersion ∧ known))

theorem discriminate (k l : Prop) :
    (test «rabbi-meir» True k l ↔ ¬test «rabbi-meir» False k l) ↔ ¬(k ↔ l) := by
  simp [test] at * <;> grind

theorem robust (k l : Prop) :
    (test «rabbi-meir» True k l ∧ test «rabbi-meir» False k l) ↔ k ∧ l := by
  simp [test] at * <;> grind

end Talmud.VerificationStage
