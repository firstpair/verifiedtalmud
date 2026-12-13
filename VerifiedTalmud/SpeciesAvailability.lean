import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 27a:21-24. Rav Ḥanan bar Rava distinguishes possession from joint taking. Rabbi Yehuda requires binding.
MODEL: Compare the initial availability reading with the stringent binding test. Assume one available specimen per distinct species and otherwise proper taking.
-/
namespace Talmud.SpeciesAvailability
open Catalog

def test (v : Person) (fruit other : Nat) (bound : Prop) := fruit=2 ∧ other=2 ∧ (v=«rav-hanan-b-rabbah» ∨ bound)

theorem gap (f o : Nat) (b : Prop) :
    (test «rav-hanan-b-rabbah» f o b ∧ ¬test «rabbi-yehudah-b-ilai» f o b) ↔ f+o=4 ∧ f=o ∧ ¬b := by
  simp [test,«rav-hanan-b-rabbah»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem bound (f o : Nat) (b : Prop) (h : f≤2) (k : o≤2) :
    test «rabbi-yehudah-b-ilai» f o b ↔ f+o≥4 ∧ b := by
  simp [test,«rav-hanan-b-rabbah»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SpeciesAvailability
