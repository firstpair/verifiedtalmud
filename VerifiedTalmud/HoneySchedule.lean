import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 36a:8-11. Rabbi Yehoshua’s corrected instruction separates the first day from later days for kneading with honey.
MODEL: Compare only this timing instruction within a positive numbered festival interval. Do not treat the retracted milk version as operative.
-/
namespace Talmud.HoneySchedule
open Catalog

def test (v : Person) (day : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ 1<day

theorem shift (d n : Nat) (h : 0<d) :
    (¬test «rabbi-yehoshua-b-hananyah» d ∧ test «rabbi-yehoshua-b-hananyah» (d+n)) ↔ d=1 ∧ 0<n := by
  simp [test] at * <;> omega

theorem interior (a b c : Nat) (h : a≤b) (k : b≤c) (p : test «rabbi-yehoshua-b-hananyah» a) :
    test «rabbi-yehoshua-b-hananyah» b ∧ test «rabbi-yehoshua-b-hananyah» c := by
  simp [test] at * <;> omega

end Talmud.HoneySchedule
