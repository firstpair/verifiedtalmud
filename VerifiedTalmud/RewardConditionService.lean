import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 19a:4. Rabbi Elazar’s distinction between delight in commandments and delight in reward is compared with serving without conditions.
MODEL: Model willingness to serve with and without the prospect of payment. Require actual service as well as independence from reward.
-/
namespace Talmud.RewardConditionService
open Catalog

def test (v : Person) (a b : Prop) := v=«rabbi-elazar-b-pedat» ∧ (a ∧ (a ↔ b))

theorem criterion (a b : Prop) (h : a) :
    ¬test «rabbi-elazar-b-pedat» a b ↔ ¬b := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) :
    test «rabbi-elazar-b-pedat» (a ∧ c) (b ∧ d) ↔ test «rabbi-elazar-b-pedat» a b ∧ test «rabbi-elazar-b-pedat» c d := by
  simp [test] at * <;> grind

end Talmud.RewardConditionService
