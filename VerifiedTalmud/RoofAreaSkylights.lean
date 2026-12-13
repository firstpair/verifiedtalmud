import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 7:1:3. Rav allows even two kor while Samuel stops at two beit seah.
MODEL: Use thirty seah per kor and restrict the comparison to positive whole areas up to the largest stated example.
-/
namespace Talmud.RoofAreaSkylights
open Catalog

def test (v : Person) (x : Nat) := 0<x ∧ (v=«rav» ∧ x≤60 ∨ v=«shmuel-(amora)» ∧ x≤2)

theorem criterion (x y : Nat) (h : test «shmuel-(amora)» x) (k : test «shmuel-(amora)» y) :
    test «rav» (x+y) ∧ (test «shmuel-(amora)» (x+y) ↔ x=1 ∧ y=1) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (x : Nat) :
    test «rav» x ∧ ¬test «shmuel-(amora)» x ↔ 3≤x ∧ x≤60 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.RoofAreaSkylights
