import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 4b:5. Rabbi Yoḥanan ben Dehavai reports Rabbi Yehuda’s reciprocal reading of seeing and appearing.
MODEL: Test the two-eye condition alone against a weaker ability to see with either eye.
-/
namespace Talmud.BinocularReading
open Catalog

def test (v : Person) (l r : Prop) := v=«rabbi-yehudah-b-ilai» ∧ l ∧ r

theorem difference (l r : Prop) :
    ((l ∨ r) ∧ ¬test «rabbi-yehudah-b-ilai» l r) ↔ ¬(l ↔ r) := by
  simp [test] at * <;> grind

theorem alternation (l r : Prop) (h : ¬test «rabbi-yehudah-b-ilai» l r) :
    (test «rabbi-yehudah-b-ilai» (l ∨ r) (r ∨ l) ∧ ¬test «rabbi-yehudah-b-ilai» r l) ↔ ¬(l ↔ r) := by
  simp [test] at * <;> grind

end Talmud.BinocularReading
