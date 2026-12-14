import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 34a:15-17. Rava’s objection compares an ordinary instruction with an exclusive instruction.
MODEL: Take a positive wheat quantity as fulfillment of the requested component and barley as the sole possible addition.
-/
namespace Talmud.WheatOnlyInstruction
open Catalog

def test (v : Person) (e : Prop) (x y : Nat) := v=«rava» ∧ (0<x ∧ (e → y=0))

theorem criterion (x y : Nat) :
    test «rava» False x y ∧ ¬test «rava» True x y ↔ 0<x ∧ 0<y := by
  simp [test] at * <;> grind

theorem boundary (x y k : Nat) (q : test «rava» False x y) :
    test «rava» True x (y-k) ↔ y≤k := by
  simp [test] at * <;> grind

end Talmud.WheatOnlyInstruction
