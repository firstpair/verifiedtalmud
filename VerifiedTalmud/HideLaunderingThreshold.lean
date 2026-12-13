import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 93b:15-16. Rabbi Yehuda requires laundering for the flayed hide while the next opinion requires further suitability.
MODEL: Hold the affected area fixed. Compare flaying alone with the added requirements of susceptibility and washability. Do not identify the second Rabbi Elazar beyond the supplied name.
-/
namespace Talmud.HideLaunderingThreshold
open Catalog

def test (v : Person) (f s b : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (f ∧ ¬(s ∧ b))

theorem criterion (f s b : Prop) :
    (test «rabbi-yehudah-b-ilai» f s b ∧ ¬test «rabbi-yehudah-b-ilai» f True b) ↔ f ∧ ¬s ∧ b := by
  simp [test] at * <;> grind

theorem boundary (f s b : Prop) (q : test «rabbi-yehudah-b-ilai» f s b) :
    (test «rabbi-yehudah-b-ilai» f True b ∧ test «rabbi-yehudah-b-ilai» f s True ↔ ¬s ∧ ¬b) := by
  simp [test] at * <;> grind

end Talmud.HideLaunderingThreshold
