import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 49b:13. Rabban Shimon ben Gamliel recalls two groups of five hundred and only two survivors.
MODEL: Take the groups as a partition. Do not identify the surviving students’ courses.
-/
namespace Talmud.HouseholdStudySurvivors
open Catalog

def test (v : Person) (lostTorah lostGreek : Nat) := v=«rabban-shimon-b-gamliel-(ii)» ∧ lostTorah≤500 ∧ lostGreek≤500 ∧ (500-lostTorah)+(500-lostGreek)=2

theorem criterion (a b : Nat) (_h : test «rabban-shimon-b-gamliel-(ii)» a b) :
    498≤a ∧ 498≤b ∧ a+b=998 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (_h : test «rabban-shimon-b-gamliel-(ii)» a b) :
    a=b ↔ a=499 := by
  simp [test] at * <;> grind

end Talmud.HouseholdStudySurvivors
