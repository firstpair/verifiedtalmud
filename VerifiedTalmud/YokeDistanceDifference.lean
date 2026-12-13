import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:5:3. Rabbi gives the full measure and Rabbi Yose son of Rabbi Yehuda says three fingerbreadths.
MODEL: Take the full measure as the width indicated in the next report and compare whole fingerbreadths.
-/
namespace Talmud.YokeDistanceDifference
open Catalog

def test (v : Person) (w d : Nat) := v=«rabi» ∧ w≤d ∨ v=«rabbi-yose-b-yehudah» ∧ 3≤d

theorem criterion (w d : Nat) :
    test «rabi» w d ∧ ¬test «rabbi-yose-b-yehudah» w d ↔ w≤d ∧ d<3 := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (w : Nat) :
    (∀ d, test «rabi» w d ↔ test «rabbi-yose-b-yehudah» w d) ↔ w=3 := by
  constructor
  · intro h
    have a := h w
    have b := h 3
    simp [test,«rabi»,«rabbi-yose-b-yehudah»] at a b <;> omega
  · intro h d
    simp [test,«rabi»,«rabbi-yose-b-yehudah»,h]

end Talmud.YokeDistanceDifference
