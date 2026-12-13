import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:5:2. Hanania ben Azzur argues from seventy years after subtracting twenty from Manasseh’s fifty-five and adding two and thirty-one.
MODEL: Treat the numerical reckoning as his argument, not a validation of the prophecy. Vary the deducted years e within the reign and the remaining term t.
-/
namespace Talmud.HananiaSeventyReckoning
open Catalog

def test (v : Person) (e t : Nat) := v=«hanania-b-azzur» ∧ (e≤55 ∧ 55-e+2+31+t=70)

theorem criterion (t : Nat) :
    test «hanania-b-azzur» 20 t ↔ t=2 := by
  simp [test] at * <;> omega

theorem boundary (e t : Nat) (h : test «hanania-b-azzur» e t) :
    e=t+18 ∧ t≤37 ∧ (test «hanania-b-azzur» (e+1) (t+1) ↔ e<55) := by
  simp [test] at * <;> omega

end Talmud.HananiaSeventyReckoning
