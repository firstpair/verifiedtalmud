import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 8:8:2. Rabbi Eleazar and Reish Lakish read the Mishnah’s apparent waiver differently, with distinct consequences for genuine assent.
MODEL: Count liable cases in a collection of genuine and merely verbal waivers under the stated family considerations.
-/
namespace Talmud.WaiverMeaning
open Catalog

def test (v : Person) (genuine verbal : Nat) := verbal+(if v=«rabbi-shimon-b-lakish» then genuine else 0)

theorem gap (a b : Nat) :
    test «rabbi-shimon-b-lakish» a b-test «rabbi-elazar-b-pedat» a b=a := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-shimon-b-lakish»] at * <;> omega

theorem identify (a b c d : Nat) (h : test «rabbi-elazar-b-pedat» a b=test «rabbi-elazar-b-pedat» c d) :
    test «rabbi-shimon-b-lakish» a b=test «rabbi-shimon-b-lakish» c d ↔ a=c ∧ b=d := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-shimon-b-lakish»] at * <;> omega

end Talmud.WaiverMeaning
