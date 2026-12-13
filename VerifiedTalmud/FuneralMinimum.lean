import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 46b:3. Rabbi Yehuda requires two flutes and one lamenting woman even for the poor.
MODEL: Count personnel with one player per flute and no double duty.
-/
namespace Talmud.FuneralMinimum
open Catalog

def test (v : Person) (flutes voices : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 2≤flutes ∧ 1≤voices

theorem tight (a b : Nat) (h : test «rabbi-yehudah-b-ilai» a b) :
    a+b≤3 ↔ a=2 ∧ b=1 := by
  simp [test] at * <;> omega

theorem robust (a b : Nat) :
    (test «rabbi-yehudah-b-ilai» (a-1) b ∧ test «rabbi-yehudah-b-ilai» a (b-1)) ↔ 3≤a ∧ 2≤b := by
  simp [test] at * <;> omega

end Talmud.FuneralMinimum
