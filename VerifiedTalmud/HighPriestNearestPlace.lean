import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 36a:4-5. The concern for the High Priest’s weakness explains the same placement under Rabbi and Rabbi Eleazar son of Rabbi Shimon.
MODEL: Assume his chosen place is admissible on both views. Compare its walking distance x with the common alternative y and the broader opinion’s extra alternative z. Treat shortest distance as the proposed explanation and allow ties.
-/
namespace Talmud.HighPriestNearestPlace
open Catalog

def test (v : Person) (x y z : Nat) := x≤y ∧ (v=«rabi» ∧ x≤z ∨ v=«rabbi-elazar-b-shimon»)

theorem criterion (x y z : Nat) :
    test «rabbi-elazar-b-shimon» x y z ∧ ¬test «rabi» x y z ↔ z<x ∧ x≤y := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (x y z : Nat) (q : test «rabi» x y z) (k : Nat) :
    test «rabi» (x+k) y z ↔ k≤min y z-x := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.HighPriestNearestPlace
