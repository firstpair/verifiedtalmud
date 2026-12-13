import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 27a:10-11. The fourth hour is reconciled with Rabbi Yehuda by advancing the endpoint and with the rabbis by halving the morning.
MODEL: Measure completed hours before the fourth begins. Generalize only the arithmetic of the one-hour advance versus a split into equal halves.
-/
namespace Talmud.MorningDoubleReading
open Catalog

def test (v : Person) (a b t : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (a=t+1 ∧ b=2*t)

theorem criterion (a b t : Nat) (h : test «rabbi-yehudah-b-ilai» a b t) :
    b+2=2*a ∧ (a=4 ↔ b=6) := by
  simp [test] at * <;> grind

theorem boundary (a b t : Nat) (h : test «rabbi-yehudah-b-ilai» a b t) :
    test «rabbi-yehudah-b-ilai» (a+1) (b+2) (t+1) ∧ ¬test «rabbi-yehudah-b-ilai» (a+1) (b+1) (t+1) := by
  simp [test] at * <;> grind

end Talmud.MorningDoubleReading
