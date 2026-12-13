import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 1:4:2. Rabbi Meir invokes an hour before sundown and Rabbi Yehuda halves the fourteenth day to explain the biblical onset.
MODEL: Compare only biblical grounds on a twelve-hour day in elapsed seasonal hours.
-/
namespace Talmud.NoonSunsetDerivations
open Catalog

def test (v : Person) (t : Nat) := t<12 ∧ ((v=«rabbi-meir» ∧ t+1≥12) ∨ (v=«rabbi-yehudah-b-ilai» ∧ 2*t≥12))

theorem criterion (t : Nat) :
    test «rabbi-yehudah-b-ilai» t ∧ ¬test «rabbi-meir» t ↔ 6≤t ∧ t<11 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (t : Nat) (h : test «rabbi-meir» t) :
    test «rabbi-yehudah-b-ilai» t ∧ t=11 := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.NoonSunsetDerivations
