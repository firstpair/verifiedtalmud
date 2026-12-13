import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:8:6. Rabbi Simon adds the judge’s restatement of the arguments to claim, reply and decision.
MODEL: Place a single recap after both arguments and before judgment on a discrete event line. This explicit ordering models the cited narrative.
-/
namespace Talmud.JudgeRepetitionOrder
open Catalog

def test (v : Person) (c r s j : Nat) := v=«rabbi-simon» ∧ (c<r ∧ r<s ∧ s<j)

theorem criterion (c r s j : Nat) (h : test «rabbi-simon» c r s j) :
    c+3≤j ∧ r+2≤j := by
  simp [test] at * <;> omega

theorem boundary (c r j : Nat) :
    (∃ s : Nat, test «rabbi-simon» c r s j) ↔ c<r ∧ r+2≤j := by
  constructor
  · rintro ⟨s,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨r+1, by simp [test] <;> omega⟩

end Talmud.JudgeRepetitionOrder
