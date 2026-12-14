import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 54b:10-12. Rava’s objection and Rav Nahman’s response test inclusion of the endpoint in the lower band.
MODEL: Use integer handbreadths and apply the proposed convention at both five and ten to classify the intermediate susceptible lengths.
-/
namespace Talmud.BedRopeEndpointShift
open Catalog

def test (v : Person) (x : Nat) := v=«rava» ∧ 5<x ∧ x≤10 ∨ v=«rav-nachman-b-yaakov» ∧ 5≤x ∧ x<10

theorem criterion (x : Nat) :
    ¬(test «rava» x ↔ test «rav-nachman-b-yaakov» x) ↔ x=5 ∨ x=10 := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (x : Nat) :
    test «rava» (x+1) ↔ test «rav-nachman-b-yaakov» x := by
  simp [test,«rava»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.BedRopeEndpointShift
