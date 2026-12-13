import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:7:6. Zeira reports a construction-order test and treats both orders as new in his own account unless there were ruined dwellings.
MODEL: Restrict to intact towns and measure on one outward ray with wall at or beyond houses. Compare the two baselines before adding a common limit.
-/
namespace Talmud.WalledCityMeasurement
open Catalog

def test (v : Person) (reported wallFirst : Prop) (houses wall origin : Nat) := v=«rav-zera» ∧ houses≤wall ∧ (reported ∧ wallFirst ∧ origin=wall ∨ ¬(reported ∧ wallFirst) ∧ origin=houses)

theorem criterion (w : Prop) (h b a o : Nat) (_h : test «rav-zera» True w h b a) (_k : test «rav-zera» False w h b o) :
    a≠o ↔ w ∧ h<b := by
  simp [test] at * <;> grind

theorem boundary (w : Prop) (h b a o : Nat) (_h : test «rav-zera» True w h b a) (_k : test «rav-zera» False w h b o) (limit pos : Nat) :
    o+limit<pos ∧ pos≤a+limit ↔ w ∧ h+limit<pos ∧ pos≤b+limit := by
  simp [test] at * <;> grind

end Talmud.WalledCityMeasurement
