import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 66a:8-10. Abaye argues from common flavor, Rava follows names and cites Rabbi Meir’s broader combination rule as an alternative explanation.
MODEL: Compare combination principles for forbidden ingredients only.
-/
namespace Talmud.SpiceCountermodel
open Catalog

def test (v : Person) (flavor name : Prop) := v=«rabbi-meir» ∨ (v=«abaye» ∧ flavor) ∨ (v=«rava» ∧ name)

theorem counter (f n : Prop) (h : f) (k : ¬n) :
    test «abaye» f n ∧ test «rabbi-meir» f n ∧ ¬test «rava» f n := by
  simp [test,«abaye»,«rava»,«rabbi-meir»] at * <;> grind

theorem further (f n : Prop) :
    (test «rabbi-meir» f n ∧ ¬test «abaye» f n ∧ ¬test «rava» f n) ↔ ¬f ∧ ¬n := by
  simp [test,«abaye»,«rava»,«rabbi-meir»] at * <;> grind

end Talmud.SpiceCountermodel
