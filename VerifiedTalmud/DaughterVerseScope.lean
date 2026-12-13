import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 76a:25. Rabbi Eliezer and Rabbi Akiva apply the verse to different conduct by a father.
MODEL: Track only their stated applications. Separate a match to an elderly man from delaying a grown daughter’s marriage, allowing a family history to include both.
-/
namespace Talmud.DaughterVerseScope
open Catalog

def test (v : Person) (e g d : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ e ∨ v=«rabbi-akiva» ∧ g ∧ d

theorem criterion (e g d : Prop) :
    test «rabbi-eliezer-b-hyrcanus» e g d ∧ ¬test «rabbi-akiva» e g d ↔ e ∧ (¬g ∨ ¬d) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (e g d : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» e g d ↔ test «rabbi-akiva» e g d) ∧ (test «rabbi-eliezer-b-hyrcanus» e g (¬d) ↔ test «rabbi-akiva» e g (¬d)) ↔ ¬e ∧ ¬g := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.DaughterVerseScope
