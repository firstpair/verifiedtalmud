import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 25b:9. Rava distinguishes covering from invisibility for two barriers to reciting Shema.
MODEL: Let c mark actual covering, s remaining visibility, and x selection of the covering test rather than the sight test. Hold unrelated conditions fixed.
-/
namespace Talmud.ShemaBarrierTests
open Catalog

def test (v : Person) (c s x : Prop) := v=«rava» ∧ ((x ∧ c) ∨ (¬x ∧ ¬s))

theorem criterion (c s : Prop) :
    test «rava» c s True ∧ ¬test «rava» c s False ↔ c ∧ s := by
  simp [test] at * <;> grind

theorem boundary (c s : Prop) :
    (test «rava» c s True ↔ test «rava» c s False) ↔ ¬(c ↔ s) := by
  simp [test] at * <;> grind

end Talmud.ShemaBarrierTests
