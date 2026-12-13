import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 17b:10. Rav’s four-cubit version and Shmuel’s central four-handbreadth test are compared for a single board.
MODEL: Use h for the handbreadth length of four cubits, with h greater than four. Ignore other defects. The quoted version for Rav is specific to this objection.
-/
namespace Talmud.FourHandbreadthPlacement
open Catalog

def test (v : Person) (c : Prop) (h n : Nat) := 4<h ∧ n<h ∧ (v=«rav» ∨ v=«shmuel-(amora)» ∧ (c → n<4))

theorem criterion (h n : Nat) (c : Prop) :
    test «rav» c h n ∧ ¬test «shmuel-(amora)» c h n ↔ c ∧ 4≤n ∧ n<h := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (h : Nat) (q : 4<h) (c : Prop) :
    test «rav» c h 4 ∧ (test «shmuel-(amora)» c h 4 ↔ ¬c) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FourHandbreadthPlacement
