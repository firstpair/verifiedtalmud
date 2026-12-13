import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 2:8:1. Rabbi Illai reports Rabbi Eliezer’s distinction between a resident who forgot the eruv and the other residents.
MODEL: Fix the reported courtyard case with a single omission. Track access to the omitted resident’s home in each direction and count parties other than the one who forgot. Exclude other homes.
-/
namespace Talmud.CourtyardForgottenParticipant
open Catalog

def test (v : Person) (n t : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ (1≤n ∧ t+1=n)

theorem criterion (n t : Nat) (h : test «rabbi-eliezer-b-hyrcanus» n t) :
    2*t+2=2*n ∧ t<n := by
  simp [test] at * <;> omega

theorem boundary (n t m u : Nat) (h : test «rabbi-eliezer-b-hyrcanus» n t) (q : test «rabbi-eliezer-b-hyrcanus» m u) :
    test «rabbi-eliezer-b-hyrcanus» (n+m) (t+u+1) ∧ ¬test «rabbi-eliezer-b-hyrcanus» (n+m) (t+u) := by
  simp [test] at * <;> omega

end Talmud.CourtyardForgottenParticipant
