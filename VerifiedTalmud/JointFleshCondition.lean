import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 128b:16-17. Rabbi Akiva requires sinews and bones while Rabbi Yehuda HaNasi also requires flesh.
MODEL: Test only the disputed composition of a detached part, including the example of a joint.
-/
namespace Talmud.JointFleshCondition
open Catalog

def test (v : Person) (s b f : Prop) := s ∧ b ∧ (v=«rabbi-akiva» ∨ v=«rabi» ∧ f)

theorem criterion (s b f : Prop) :
    test «rabbi-akiva» s b f ∧ ¬test «rabi» s b f ↔ s ∧ b ∧ ¬f := by
  simp [test,«rabbi-akiva»,«rabi»] at * <;> grind

theorem boundary (s b f : Prop) :
    (test «rabi» s b f ∨ test «rabi» s b (¬f)) ∧ ¬(test «rabi» s b f ∧ test «rabi» s b (¬f)) ↔ test «rabbi-akiva» s b f := by
  simp [test,«rabbi-akiva»,«rabi»] at * <;> grind

end Talmud.JointFleshCondition
