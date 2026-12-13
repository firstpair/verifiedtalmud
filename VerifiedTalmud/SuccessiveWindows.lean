import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 29a:5-6. Rabbi Meir puts the two legal capacities in successive periods. The Sages start the fine earlier.
MODEL: Compare the monetary window only, with an abstract earlier lower threshold for the Sages.
-/
namespace Talmud.SuccessiveWindows
open Catalog

def test (v : Person) (change adult time : Nat) := v=«rabbi-meir» ∧ change≤time ∧ time<adult

theorem gap (e c a t : Nat) (k : c≤a) :
    ((e≤t ∧ t<a) ∧ ¬test «rabbi-meir» c a t) ↔ e≤t ∧ t<c := by
  simp [test] at * <;> omega

theorem span (c a t k : Nat) (h : test «rabbi-meir» c a t) :
    test «rabbi-meir» c a (t+k) ↔ k<a-t := by
  simp [test] at * <;> omega

end Talmud.SuccessiveWindows
