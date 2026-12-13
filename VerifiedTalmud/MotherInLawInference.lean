import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 61b:11. Rabbi Yehuda invokes concern for the daughter and embarrassment before the son-in-law.
MODEL: Test this specific explanation of an undisclosed exchange. Concern motivates exchange of spoiled food and embarrassment explains silence.
-/
namespace Talmud.MotherInLawInference
open Catalog

def test (v : Person) (spoiled concern embarrassed : Prop) := v=«rabbi-yehudah-b-ilai» ∧ spoiled ∧ concern ∧ embarrassed

theorem criterion (s c e : Prop) :
    (test «rabbi-yehudah-b-ilai» s c True ∧ ¬test «rabbi-yehudah-b-ilai» s c e) ↔ s ∧ c ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (s c e : Prop) (h : s) (n : ¬test «rabbi-yehudah-b-ilai» s c e) :
    (test «rabbi-yehudah-b-ilai» s c True ∨ test «rabbi-yehudah-b-ilai» s True e) ↔ ¬(c ↔ e) := by
  simp [test] at * <;> grind

end Talmud.MotherInLawInference
