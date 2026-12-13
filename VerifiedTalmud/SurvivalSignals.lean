import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 57b:13. Rav Huna cites twelve months and Rabbi cites thirty days. Objections contest the reliability of such signs.
MODEL: Compare proposed waiting periods only, stipulating thirty days per month for calculation.
-/
namespace Talmud.SurvivalSignals
open Catalog

def test (v : Person) (days : Nat) := v=«rav-huna» ∧ 360≤days ∨ v=«rabi» ∧ 30≤days

theorem criterion (d k : Nat) (_h : test «rabi» d) (_j : ¬test «rav-huna» d) :
    test «rav-huna» (d+k) ↔ 360-d≤k := by
  simp [test,«rav-huna»,«rabi»] at * <;> grind

theorem boundary (d : Nat) :
    (test «rabi» d ∧ ¬test «rav-huna» d ∧ test «rav-huna» (d+1)) ↔ d=359 := by
  simp [test,«rav-huna»,«rabi»] at * <;> grind

end Talmud.SurvivalSignals
