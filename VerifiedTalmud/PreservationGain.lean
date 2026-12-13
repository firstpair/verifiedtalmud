import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 8a:10-11. Rava’s exceptions turn on preservation of value and the loss of suitability as a gift.
MODEL: Compare values with the counterfactual outcome, holding other benefits fixed. Only a strict gain counts here.
-/
namespace Talmud.PreservationGain
open Catalog

def test (v : Person) (withoutAct afterAct : Nat) := v=«rava» ∧ withoutAct<afterAct

theorem criterion (w a c : Nat) (_h : test «rava» w a) :
    ¬test «rava» (w+c) a ↔ a-w≤c := by
  simp [test] at * <;> grind

theorem boundary (w a x : Nat) :
    test «rava» w a ∧ ¬test «rava» x a ↔ w<a ∧ a≤x := by
  simp [test] at * <;> grind

end Talmud.PreservationGain
