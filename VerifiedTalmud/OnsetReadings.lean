import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 77a:2-3. Rav Yehuda reads newly developed conditions and extends the ruling to prior ones. Ḥiyya bar Rav reads existing conditions only.
MODEL: Restrict to the first opinion’s noncompulsion rule. Count preexisting onset through the marriage date.
-/
namespace Talmud.OnsetReadings
open Catalog

def test (v : Person) (onset marriage : Nat) := v=«rav-yehudah-b-yechezkel» ∨ onset≤marriage

theorem range (d m : Nat) :
    (test «rav-yehudah-b-yechezkel» d m ∧ ¬test «rav-hiyya-b-rav» d m) ↔ m<d := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-hiyya-b-rav»] at * <;> omega

theorem uncertainty (a b m : Nat) (_h : a≤b) :
    (test «rav-hiyya-b-rav» a m ∧ ¬test «rav-hiyya-b-rav» b m) ↔ a≤m ∧ m<b := by
  simp [test,«rav-yehudah-b-yechezkel»,«rav-hiyya-b-rav»] at * <;> omega

end Talmud.OnsetReadings
