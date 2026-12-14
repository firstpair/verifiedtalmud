import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 9a:29-31. Rabbi Yohanan distinguishes five persons in one lapse from five lapses involving one person.
MODEL: Restrict to the two cited arrangements. Count by distinct persons and test the competing rule of counting lapses.
-/
namespace Talmud.LapseMultiplicityCount
open Catalog

def test (v : Person) (p l n : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (((p=5 ∧ l=1) ∨ (p=1 ∧ l=5)) ∧ n=p)

theorem criterion (p l n : Nat) (h : test «rabbi-yochanan-b-napacha» p l n) :
    n≠l ∧ (n=l+4 ∨ l=n+4) := by
  simp [test] at * <;> grind

theorem boundary (p l n : Nat) (h : test «rabbi-yochanan-b-napacha» p l n) :
    test «rabbi-yochanan-b-napacha» l p (6-n) ∧ ¬test «rabbi-yochanan-b-napacha» l p n := by
  simp [test] at * <;> grind

end Talmud.LapseMultiplicityCount
