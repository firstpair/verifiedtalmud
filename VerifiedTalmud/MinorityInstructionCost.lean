import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 1:1:10. Samuel and Rabbi Yohanan disagree over individual offerings where a minority acted on instruction.
MODEL: Fix reliance on the court and one individual charge per actor under Samuel. Count neither a communal bull nor cases at or above half. The challenges to this contrast remain open.
-/
namespace Talmud.MinorityInstructionCost
open Catalog

def test (v : Person) (x y t : Nat) := x+x<y ∧ (v=«shmuel-(amora)» ∧ t=x ∨ v=«rabbi-yochanan-b-napacha» ∧ t=0)

theorem criterion (x y t : Nat) (h : test «shmuel-(amora)» x y t) :
    test «rabbi-yochanan-b-napacha» x y t ↔ x=0 := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (x y t : Nat) (h : test «shmuel-(amora)» x y t) :
    2*t+1≤y ∧ ¬test «shmuel-(amora)» (x+1) y t := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.MinorityInstructionCost
