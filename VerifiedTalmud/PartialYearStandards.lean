import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 45a:1. Rabbi Yoḥanan’s interpretation accommodates both one-day and thirty-day year conventions.
MODEL: Compare completion of a partial year only. The two thresholds represent rival conventions.
-/
namespace Talmud.PartialYearStandards
open Catalog

def test (v : Person) (days : Nat) (long : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ((long ∧ days≥30) ∨ (¬long ∧ days≥1))

theorem criterion (d : Nat) :
    test «rabbi-yochanan-b-napacha» d False ∧ ¬test «rabbi-yochanan-b-napacha» d True ↔ 0<d ∧ d<30 := by
  simp [test] at * <;> grind

theorem boundary (d k : Nat) (_h : test «rabbi-yochanan-b-napacha» d False) (_n : ¬test «rabbi-yochanan-b-napacha» d True) :
    test «rabbi-yochanan-b-napacha» (d+k) True ∧ k≤29 ↔ 30-d≤k ∧ k≤29 := by
  simp [test] at * <;> grind

end Talmud.PartialYearStandards
