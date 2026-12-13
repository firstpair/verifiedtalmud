import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 140b:3. Abaye invokes readiness to study Torah. Rava counters a study-dependent reading and substitutes inheritance in larger estates.
MODEL: Compare possible grounds for Admon’s challenge, without treating study as established inheritance law.
-/
namespace Talmud.AdmonReason
open Catalog

def test (v : Person) (study heir : Prop) := (v=«abaye» ∧ study) ∨ (v=«rava» ∧ heir)

theorem objection (s i : Prop) :
    (test «rava» s i ∧ ¬test «abaye» s i) ↔ i ∧ ¬s := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem independence (i : Prop) :
    (test «rava» True i ↔ test «rava» False i) ∧ ¬(test «abaye» True i ↔ test «abaye» False i) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.AdmonReason
