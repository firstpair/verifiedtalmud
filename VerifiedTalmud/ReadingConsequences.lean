import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 76b:5-8. Abaye places the difference between Rabbi Yishmael and Rabbi Akiva in exegesis. Rava identifies a practical difference after the wife’s death.
MODEL: Count only cases that distinguish legal consequences in the cited comparison. Do not infer permission from lesser liability.
-/
namespace Talmud.ReadingConsequences
open Catalog

def test (v : Person) (alive afterDeath : Nat) := if v=«rava» then afterDeath else 0*alive

theorem discriminate (a b : Nat) :
    test «abaye» a b<test «rava» a b ↔ 0<b := by
  simp [test,«abaye»,«rava»] at * <;> omega

theorem recover (a b c d : Nat) (h : a+b=c+d) :
    test «rava» a b=test «rava» c d ↔ a=c ∧ b=d := by
  simp [test] at * <;> omega

end Talmud.ReadingConsequences
