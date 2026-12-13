import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 99b:12-15. Rav Huna considers a gap of four while Rabbi Yohanan explains the adjacent case by combining pit and rim.
MODEL: Compare the separated rim-height test with the adjacent combined-height test on identical cistern dimensions in their respective settings. Measure in handbreadths.
-/
namespace Talmud.CisternGapReadings
open Catalog

def test (v : Person) (d r : Nat) := (v=«rav-huna» ∧ 10≤r) ∨ (v=«rabbi-yochanan-b-napacha» ∧ 10≤d+r)

theorem criterion (d r : Nat) :
    (test «rabbi-yochanan-b-napacha» d r ∧ ¬test «rav-huna» d r) ↔ r<10 ∧ 10-r≤d := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (d r k : Nat) (h : k≤d) :
    (test «rabbi-yochanan-b-napacha» (d-k) (r+k) ↔ test «rabbi-yochanan-b-napacha» d r) ∧ (test «rav-huna» (d-k) (r+k) ↔ 10-r≤k) := by
  simp [test,«rav-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CisternGapReadings
