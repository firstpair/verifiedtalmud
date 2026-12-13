import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 97a:5. The objection limits the broad food-cost comparison attributed to Rav Nahman to a special case.
MODEL: Analyze only the historical monetary argument. Compare production with upkeep in common units. No conclusion is drawn about permission or liability. A shortfall for one worker does not establish a general shortfall.
-/
namespace Talmud.WorkValueQualification
open Catalog

def test (v : Person) (p c : Nat) := v=«rav-nachman-b-yaakov» ∧ (p<c)

theorem criterion (p c x y : Nat) (h : test «rav-nachman-b-yaakov» p c) (q : y<x) :
    test «rav-nachman-b-yaakov» (p+x) (c+y) ↔ x-y<c-p := by
  simp [test] at * <;> omega

theorem boundary (p c x y : Nat) (h : test «rav-nachman-b-yaakov» p c) (q : p+x=c+y) :
    y<x ∧ ¬test «rav-nachman-b-yaakov» x y ∧ x-y=c-p := by
  simp [test] at * <;> grind

end Talmud.WorkValueQualification
