import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 3a:6. The challenge to heaven and earth as witnesses appeals to Resh Lakish’s account of creation depending on acceptance of Torah.
MODEL: Model the proposed conflict as a change in the witnesses’ stake across the two possible findings. Do not treat that conflict as disproving the testimony.
-/
namespace Talmud.InterestedWitnessGround
open Catalog

def test (v : Person) (surviveAcceptance surviveRefusal : Prop) := v=«rabbi-shimon-b-lakish» ∧ ¬(surviveAcceptance ↔ surviveRefusal)

theorem criterion (s r : Prop) (_h : s) :
    test «rabbi-shimon-b-lakish» s r ↔ ¬r := by
  simp [test] at * <;> grind

theorem boundary (s r : Prop) :
    test «rabbi-shimon-b-lakish» s r ↔ test «rabbi-shimon-b-lakish» (¬s) (¬r) := by
  simp [test] at * <;> grind

end Talmud.InterestedWitnessGround
