import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 36b:5. The question asks whether Hillel legislated only for his generation or for all generations.
MODEL: Measure generations from enactment and distinguish original scope from later custom. Do not choose a branch.
-/
namespace Talmud.GenerationOfProsbol
open Catalog

def test (v : Person) (g : Prop) (n : Nat) := v=«hillel» ∧ (g ∨ n=0)

theorem criterion (n : Nat) :
    test «hillel» True n ∧ ¬test «hillel» False n ↔ 0<n := by
  simp [test] at * <;> grind

theorem boundary (g : Prop) (n m : Nat) (h : test «hillel» g n) (k : 0<n) :
    test «hillel» g (n+m) ∧ test «hillel» g m := by
  simp [test] at * <;> grind

end Talmud.GenerationOfProsbol
