import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 7:2:3. Rabbi Abbahu transmits Rabbi Yohanan’s reassignment of sixth-year carryover to the seventh.
MODEL: Compare the quoted initial allocation excepting the vegetable case with the proposed correction.
-/
namespace Talmud.CarryoverYearRevision
open Catalog

def test (v w : Person) (x y n : Nat) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (n=x+y)

theorem criterion (x y n : Nat) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» x y n) :
    n-y=x ∧ (n=y ↔ x=0) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (x y n k : Nat) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» x y n) (q : k≤x) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» (x-k) (y+k) n ∧ n-(y+k)=x-k := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CarryoverYearRevision
