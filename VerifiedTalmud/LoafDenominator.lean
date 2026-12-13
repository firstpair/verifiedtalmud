import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 17b:4-6. Rabbi Yehuda HaNasi receives five for the High Priest under a half-share formulation. Abaye separately discusses indivisible loaves.
MODEL: Ask how much of a hypothetical divisible pool must be set aside to reconcile five with half. No historical allocation is inferred.
-/
namespace Talmud.LoafDenominator
open Catalog

def test (v : Person) (total outside : Nat) := v=«rabi» ∧ total-outside=2*5

theorem pool (t k : Nat) :
    test «rabi» t k ↔ t=k+10 := by
  simp [test] at * <;> omega

theorem twelve (k : Nat) :
    test «rabi» 12 k ↔ k=2 := by
  simp [test] at * <;> omega

end Talmud.LoafDenominator
