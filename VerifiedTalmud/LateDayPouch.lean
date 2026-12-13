import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 23a:17. Zeira distinguishes insufficient daylight and gives a handbreadth pouch provision.
MODEL: Model the switch to the pouch alternative, taking one handbreadth as the minimum and daylight in common time units.
-/
namespace Talmud.LateDayPouch
open Catalog

def test (v : Person) (left need width : Nat) := v=«rav-zera» ∧ left<need ∧ 1≤width

theorem criterion (l n w k : Nat) (_h : test «rav-zera» l n w) :
    ¬test «rav-zera» (l+k) n w ↔ n-l≤k := by
  simp [test] at * <;> grind

theorem boundary (l n w : Nat) :
    test «rav-zera» l n (w+1) ∧ ¬test «rav-zera» l n w ↔ l<n ∧ w=0 := by
  simp [test] at * <;> grind

end Talmud.LateDayPouch
