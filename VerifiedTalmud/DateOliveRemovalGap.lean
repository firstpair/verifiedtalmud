import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 7b:14. The two schools disagree about the removal measure for leavened food while agreeing on leaven itself.
MODEL: Measure olives o and dates d in common units and assume o is smaller. Use b for the House of Shammai and f for leavened food rather than leaven.
-/
namespace Talmud.DateOliveRemovalGap
open Catalog

def test (b f : Prop) (o d x : Nat) := (b ∧ f → d≤x) ∧ o≤x

theorem criterion (f : Prop) (o d x : Nat) (_h : o<d) :
    test False f o d x ∧ ¬test True f o d x ↔ f ∧ o≤x ∧ x<d := by
  simp [test] at * <;> grind

theorem boundary (o d x k : Nat) (q : test False True o d x) :
    test True True o d (x+k) ↔ d-x≤k := by
  simp [test] at * <;> omega

end Talmud.DateOliveRemovalGap
