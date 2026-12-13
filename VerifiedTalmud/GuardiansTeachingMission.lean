import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 1:7:3. Assi and Ammi join the delegation seeking Scripture and Mishnah teachers, rejecting the offered civic guardians as substitutes.
MODEL: Test the delegation’s shared mission. Use separate posts for the two teaching functions and count vacancies rather than persons.
-/
namespace Talmud.GuardiansTeachingMission
open Catalog

def test (v : Person) (colleague : Person) (scripture oral vacancies : Nat) := v=«rabbi-assi» ∧ colleague=«rabbi-ammi» ∧ vacancies=(if scripture=0 then 1 else 0)+(if oral=0 then 1 else 0)

theorem criterion (s o v : Nat) (_h : test «rabbi-assi» «rabbi-ammi» s o v) :
    v=2 ↔ s+o=0 := by
  simp [test,«rabbi-assi»,«rabbi-ammi»] at * <;> grind

theorem boundary (s o v : Nat) (_h : test «rabbi-assi» «rabbi-ammi» s o v) (_p : v=1) :
    test «rabbi-assi» «rabbi-ammi» (s+1) o 0 ↔ o>0 := by
  simp [test,«rabbi-assi»,«rabbi-ammi»] at * <;> grind

end Talmud.GuardiansTeachingMission
