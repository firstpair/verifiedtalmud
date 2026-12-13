import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 56b:10. Rabbi Elazar as reported by Rabbi Abbahu reads the eating formulas as extending to benefit unless specifically excepted.
MODEL: Compare only these formulas, treating an explicit exception as removal of this ground alone.
-/
namespace Talmud.BenefitException
open Catalog

def test (v : Person) (formula exception : Prop) := v=«rabbi-elazar-b-pedat» ∧ formula ∧ ¬exception

theorem split (f e : Prop) :
    (f ∧ ¬test «rabbi-elazar-b-pedat» f e) ↔ f ∧ e := by
  simp [test] at * <;> grind

theorem scope (f e g : Prop) :
    test «rabbi-elazar-b-pedat» f (e ∨ g) ↔ test «rabbi-elazar-b-pedat» f e ∧ test «rabbi-elazar-b-pedat» f g := by
  simp [test] at * <;> grind

end Talmud.BenefitException
