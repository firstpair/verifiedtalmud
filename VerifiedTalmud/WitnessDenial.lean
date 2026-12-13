import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 87b:21-22. Rabbi Meir argues from the force of two witnesses. The response allows an explanation consistent with intentional conduct.
MODEL: Distinguish testimony to the act from knowledge of inadvertence. Model the stated rebuttal only.
-/
namespace Talmud.WitnessDenial
open Catalog

def test (v : Person) (witnessed inadvertent : Prop) := v=«rabbi-meir» ∧ witnessed ∧ ¬inadvertent

theorem counter (w i : Prop) :
    test «rabbi-meir» w i ↔ ¬(w → i) := by
  simp [test] at * <;> grind

theorem missing (w i : Prop) (h : test «rabbi-meir» w i) :
    ¬test «rabbi-meir» w (¬i) ∧ (w ∧ ¬(w ∧ i)) := by
  simp [test] at * <;> grind

end Talmud.WitnessDenial
