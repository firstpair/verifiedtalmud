import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:2:14. Samuel bar Isaac compares patriarchal burial with the stated arrangement of three couches around the most important occupant.
MODEL: Represent adjacent places by consecutive numbers from above to below. Keep the individual patriarchs’ order unspecified.
-/
namespace Talmud.PatriarchCouchOrder
open Catalog

def test (v : Person) (chief second third : Nat) := v=«rabbi-shmuel-b-yitzhak» ∧ second+1=chief ∧ chief+1=third

theorem criterion (a b c : Nat) (_h : test «rabbi-shmuel-b-yitzhak» a b c) :
    b+c=2*a ∧ c-b=2 := by
  simp [test] at * <;> grind

theorem boundary (b c : Nat) :
    (∃ a, test «rabbi-shmuel-b-yitzhak» a b c) ↔ c=b+2 := by
  constructor
  · rintro ⟨a,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨b+1,by simp [test] <;> omega⟩

end Talmud.PatriarchCouchOrder
