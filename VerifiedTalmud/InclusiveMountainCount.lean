import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 4b:5-6. Rabbi Akiva’s account counts twenty-four days of Sivan and sixteen of Tammuz. Rabbi Yose the Galilean includes the six seclusion days within forty.
MODEL: Let overlap range from zero to six. Count descent on the next day after the total elapsed span.
-/
namespace Talmud.InclusiveMountainCount
open Catalog

def test (v : Person) (overlap day : Nat) := v=«rabbi-akiva» ∧ 24+day=40+1 ∨ v=«rabbi-yose-hagelili» ∧ overlap≤6 ∧ 24+day+overlap=40+6+1

theorem criterion (o d a : Nat) (h : test «rabbi-akiva» o a) (k : test «rabbi-yose-hagelili» o d) :
    a=17 ∧ d-a=6-o ∧ (a=d ↔ o=6) := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (o d : Nat) (k : test «rabbi-yose-hagelili» o d) :
    17≤d ∧ d≤23 ∧ (d=23 ↔ o=0) := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.InclusiveMountainCount
