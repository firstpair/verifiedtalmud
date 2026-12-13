import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 26a:3-5. Rabbi Akiva challenges Rabbi Yishmael to extend from neutral subject matter to past speech.
MODEL: Restrict to temporal scope and whether the neutral case is included by expansion. Beneficial or harmful content passes the original subject test.
-/
namespace Talmud.PastOathExtension
open Catalog

def test (v : Person) (f h n : Prop) := (h ∨ n) ∧ (v=«rabbi-akiva» ∨ v=«rabbi-yishmael-b-elisha» ∧ f)

theorem criterion (f h n : Prop) :
    test «rabbi-akiva» f h n ∧ ¬test «rabbi-yishmael-b-elisha» f h n ↔ ¬f ∧ (h ∨ n) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (f h : Prop) :
    test «rabbi-yishmael-b-elisha» f h True ∧ ¬test «rabbi-akiva» f h False ↔ f ∧ ¬h := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.PastOathExtension
