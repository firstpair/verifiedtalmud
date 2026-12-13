import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 86a:10-15. Abaye cites one handbreadth visible for a lower divider and one submerged for an upper one.
MODEL: Compare only these numerical margins on a ten-handbreadth divider. Joint compliance does not resolve placement.
-/
namespace Talmud.CisternReeds
open Catalog

def test (v : Person) (wet dry : Nat) := v=«abaye» ∧ wet+dry=10 ∧ 1≤wet ∧ 1≤dry

theorem rise (w d k : Nat) (h : test «abaye» w d) :
    test «abaye» (w+k) (d-k) ↔ k<d := by
  simp [test] at * <;> omega

theorem bothWays (w d k : Nat) (h : test «abaye» w d) :
    (test «abaye» (w+k) (d-k) ∧ test «abaye» (w-k) (d+k)) ↔ k<min w d := by
  simp [test] at * <;> omega

theorem maximal (w d : Nat) (h : test «abaye» w d) :
    (test «abaye» (w+4) (d-4) ∧ test «abaye» (w-4) (d+4)) ↔ w=5 ∧ d=5 := by
  simp [test] at * <;> omega

end Talmud.CisternReeds
