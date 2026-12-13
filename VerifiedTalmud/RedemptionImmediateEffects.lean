import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 12b:23-27. Rav Nahman’s immediate donkey redemption and Rava’s qualification about a son distinguish timing of effectiveness.
MODEL: Take elapsed full days. Model effectiveness now with other requirements met, distinguishing it from advance payment for later effect. Compare the immediate donkey reading to the thirty-day son threshold.
-/
namespace Talmud.RedemptionImmediateEffects
open Catalog

def test (v : Person) (d t : Nat) := d≤t ∧ (v=«rav-nachman-b-yaakov» ∨ v=«rava» ∧ 30≤t)

theorem criterion (d t : Nat) :
    test «rav-nachman-b-yaakov» d t ∧ ¬test «rava» d t ↔ d≤t ∧ t<30 := by
  simp [test,«rav-nachman-b-yaakov»,«rava»] at * <;> grind

theorem boundary (d t k : Nat) (q : test «rav-nachman-b-yaakov» d t) (h : ¬test «rava» d t) :
    test «rava» d (t+k) ↔ 30-t≤k := by
  simp [test,«rav-nachman-b-yaakov»,«rava»] at * <;> grind

end Talmud.RedemptionImmediateEffects
