import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 94a:6. Shimon ben Elazar gives a choice between claiming the improvement and simply returning the item.
MODEL: Take the owner’s net recovery as the enhanced value less any reimbursed difference, excluding other damages.
-/
namespace Talmud.RobberEnhancementOption
open Catalog

def test (v : Person) (original gain net : Nat) := v=«rabbi-shimon-b-elazar» ∧ (net=original+gain ∨ net+gain=original+gain)

theorem criterion (o g n : Nat) :
    test «rabbi-shimon-b-elazar» o g n ↔ n=o ∨ n=o+g := by
  simp [test] at * <;> grind

theorem boundary (o g a b : Nat) (_h : test «rabbi-shimon-b-elazar» o g a) (_k : test «rabbi-shimon-b-elazar» o g b) (_l : a<b) :
    b-a=g ∧ 0<g := by
  simp [test] at * <;> grind

end Talmud.RobberEnhancementOption
