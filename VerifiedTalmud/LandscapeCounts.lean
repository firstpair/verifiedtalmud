import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 59a:13. Abaye combines the blessing lists. Rava distinguishes storms from mountains.
MODEL: Count listed formulations per instance, not practical recitation.
-/
namespace Talmud.LandscapeCounts
open Catalog

def test (v : Person) (storm mountain : Nat) := 2*storm+mountain+(if v=«abaye» then mountain else 0)

theorem gap (a b : Nat) :
    test «abaye» a b-test «rava» a b=b := by
  simp [test,«abaye»,«rava»] at * <;> omega

theorem recover (a b c d : Nat) (h : test «abaye» a b=test «abaye» c d) (k : test «rava» a b=test «rava» c d) :
    a=c ∧ b=d := by
  simp [test,«abaye»,«rava»] at * <;> omega

end Talmud.LandscapeCounts
