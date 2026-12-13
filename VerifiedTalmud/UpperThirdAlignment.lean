import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 4:12:3. Shmuel divides the opening in thirds and Rav Huna first halves it and then divides.
MODEL: Read the latter as the first third of the upper half. Model ideal point positions from the floor without scroll thickness or unusually high gates.
-/
namespace Talmud.UpperThirdAlignment
open Catalog

def test (v : Person) (h x : Nat) := v=«shmuel-(amora)» ∧ 3*x=2*h ∨ v=«rav-huna» ∧ h≤2*x ∧ 3*(2*x-h)=h

theorem criterion (h x : Nat) :
    test «shmuel-(amora)» h x ↔ test «rav-huna» h x := by
  simp [test,«shmuel-(amora)»,«rav-huna»] at * <;> grind

theorem boundary (h x : Nat) (q : test «shmuel-(amora)» h x) :
    2*(h-x)=x ∧ test «rav-huna» (h+3) (x+2) := by
  simp [test,«shmuel-(amora)»,«rav-huna»] at * <;> grind

end Talmud.UpperThirdAlignment
