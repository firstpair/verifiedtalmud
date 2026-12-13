import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 9:6:12. Samuel’s teaching selects the better of the original and replacement when both become available.
MODEL: Use a common ordered measure x and y of quality, with p the chosen and r the remaining quality. Permit either object at ties and do not identify quality with eventual proceeds.
-/
namespace Talmud.RecoveredPaschalChoice
open Catalog

def test (v : Person) (x y p r : Nat) := v=«shmuel-(amora)» ∧ (((p=x ∧ r=y) ∨ (p=y ∧ r=x)) ∧ r≤p)

theorem criterion (x y p r : Nat) (q : test «shmuel-(amora)» x y p r) :
    p=max x y ∧ p+r=x+y := by
  simp [test] at * <;> omega

theorem boundary (x y p r : Nat) (q : test «shmuel-(amora)» x y p r) :
    (test «shmuel-(amora)» y x p r ∧ (test «shmuel-(amora)» x y r p ↔ x=y)) := by
  simp [test] at * <;> grind

end Talmud.RecoveredPaschalChoice
