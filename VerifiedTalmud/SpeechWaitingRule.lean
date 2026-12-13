import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 23:3:1. Abba Shaul gives permission to speak as a sufficient ground for waiting at the boundary.
MODEL: Test two purposes separately. Do not assume a converse.
-/
namespace Talmud.SpeechWaitingRule
open Catalog

def test (v : Person) (speak wait : Prop) := v=«abba-shaul» ∧ (speak → wait)

theorem criterion (a b c d : Prop) (h : test «abba-shaul» a b) (k : test «abba-shaul» c d) (n : ¬(b ∧ d)) :
    ¬a ∨ ¬c := by
  simp [test] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «abba-shaul» a b) (k : test «abba-shaul» c d) (n : a ∨ c) (u : ¬b) :
    c ∧ d := by
  simp [test] at * <;> grind

end Talmud.SpeechWaitingRule
