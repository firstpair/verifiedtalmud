import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 38a:6. Rav reports extension of the penalty after intentional leaving was passed off as forgetfulness.
MODEL: Consider only these two accounts of leaving food, without extending the penalty to inadvertent cooking.
-/
namespace Talmud.ForgetfulnessDecree
open Catalog

def test (v : Person) (later forgetful : Prop) := v=«rav» ∧ (later ∨ ¬forgetful)

theorem newCases (f : Prop) :
    (test «rav» True f ∧ ¬test «rav» False f) ↔ f := by
  simp [test] at * <;> grind

theorem motive (l : Prop) :
    (test «rav» l False ↔ test «rav» l True) ↔ l := by
  simp [test] at * <;> grind

end Talmud.ForgetfulnessDecree
