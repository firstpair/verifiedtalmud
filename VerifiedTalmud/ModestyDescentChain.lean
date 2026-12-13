import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 13b:1. Rachel to Saul and Saul to Esther form two links in the reward narrative.
MODEL: Use positive but unspecified generational distances and infer descent by composition. Do not quantify merit.
-/
namespace Talmud.ModestyDescentChain
open Catalog

def test (v w : Person) (n : Nat) := 0<n ∧ (v=«rachel» ∧ w=«king-saul» ∨ v=«king-saul» ∧ w=«esther»)

theorem criterion (w : Person) (i j : Nat) (h : test «rachel» w i) (q : test w «esther» j) :
    w=«king-saul» ∧ 2≤i+j ∧ ¬test «rachel» «esther» (i+j) := by
  simp [test,«rachel»,«king-saul»,«esther»] at * <;> grind

theorem boundary (w x z : Person) (i j : Nat) (h : test w x i) (q : test x z j) :
    w=«rachel» ∧ z=«esther» ∧ w≠z := by
  simp [test,«rachel»,«king-saul»,«esther»] at * <;> grind

end Talmud.ModestyDescentChain
