import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 87b:6. Rava’s year-round confession joins a request about future conduct to a request for past wrongdoing.
MODEL: Model satisfaction of both requests. Where past sins exist require cleansing without suffering. Keep the future petition independent.
-/
namespace Talmud.ConfessionDualPetition
open Catalog

def test (v : Person) (f p c r : Prop) := v=«rava» ∧ (f ∧ (p → c ∧ ¬r))

theorem criterion (f p c r : Prop) (h : test «rava» f p c r) :
    (r ∨ ¬c → ¬p) ∧ ¬test «rava» (¬f) p c r := by
  simp [test] at * <;> grind

theorem boundary (f c r : Prop) :
    test «rava» f False c r ∧ ¬test «rava» f True c r ↔ f ∧ (¬c ∨ r) := by
  simp [test] at * <;> grind

end Talmud.ConfessionDualPetition
