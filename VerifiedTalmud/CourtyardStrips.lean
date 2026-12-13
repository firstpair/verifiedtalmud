import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:7:2. Rabbi describes two additional eleven-cubit spaces alongside the discussion of the altar’s northern area.
MODEL: Count them as consecutive distinct strips starting at a variable origin, without reconstructing the entire courtyard.
-/
namespace Talmud.CourtyardStrips
open Catalog

def test (v : Person) (x a b : Nat) := v=«rabi» ∧ (a=x+11 ∧ b=a+11)

theorem criterion (x a b : Nat) (h : test «rabi» x a b) :
    b-x=22 ∧ 2*a=x+b := by
  simp [test] at * <;> grind

theorem boundary (x a b d : Nat) (h : test «rabi» x a b) (q : x≤d) (r : d≤b) :
    d-x<b-d ↔ d<a := by
  simp [test] at * <;> grind

end Talmud.CourtyardStrips
