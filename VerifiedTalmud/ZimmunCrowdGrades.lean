import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 7:3:1. Rabbi Yose the Galilean grades the blessing by crowd size. Rabbi Akiva adduces the same synagogue formula for few and many.
MODEL: Model the first change above the ten-person form at one hundred. Compare only whether an expansion beyond the ten-person form is called for. Ignore the leader’s grammatical variation.
-/
namespace Talmud.ZimmunCrowdGrades
open Catalog

def test (v : Person) (count : Nat) (expanded : Prop) := 10≤count ∧ (v=«rabbi-yose-hagelili» ∧ (expanded ↔ 100≤count) ∨ v=«rabbi-akiva» ∧ ¬expanded)

theorem criterion (n : Nat) :
    (∃ p : Prop, test «rabbi-yose-hagelili» n p ∧ test «rabbi-akiva» n p) ↔ 10≤n ∧ n<100 := by
  constructor
  · rintro ⟨p,h,k⟩
    simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind
  · intro h
    exact ⟨False,by simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] <;> omega⟩

theorem boundary (n k : Nat) (_h : test «rabbi-yose-hagelili» n False) :
    test «rabbi-yose-hagelili» (n+k) True ∧ test «rabbi-akiva» (n+k) False ↔ 100-n≤k := by
  simp [test,«rabbi-yose-hagelili»,«rabbi-akiva»] at * <;> grind

end Talmud.ZimmunCrowdGrades
