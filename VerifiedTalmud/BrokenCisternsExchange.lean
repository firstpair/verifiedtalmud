import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 5b:1-2. The baraita contrasts the peoples who keep their object of worship despite contrary evidence with the double wrong of exchange.
MODEL: The peoples are collective. Model abandonment and recourse to an ineffective substitute as distinct charges. Knowledge of the rival’s strength is compatible with retention.
-/
namespace Talmud.BrokenCisternsExchange
open Catalog

def test (abandon replaceUseful replaceBroken : Prop) (charges : Nat) := (replaceUseful ∨ replaceBroken → abandon) ∧ ¬(replaceUseful ∧ replaceBroken) ∧ (abandon ∧ replaceBroken ∧ charges=2 ∨ abandon ∧ ¬replaceBroken ∧ charges=1 ∨ ¬abandon ∧ charges=0)

theorem criterion (a u b : Prop) (c : Nat) (_h : test a u b c) :
    1<c ↔ a ∧ ¬u ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a u : Prop) (c : Nat) (_h : test a u False c) :
    0<c ↔ a := by
  simp [test] at * <;> grind

end Talmud.BrokenCisternsExchange
