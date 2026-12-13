import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 51b:18. The two schools differ about returning to the meal site but agree on a limit at digestion.
MODEL: Model a positive travel delay, a time of recall and an exclusive endpoint. No fixed digestion duration assumed.
-/
namespace Talmud.ForgottenGraceTravel
open Catalog

def test (r d t : Nat) := r<t ∧ t≤r+d

theorem criterion (r d t : Nat) (h : test r d t) :
    0<d ∧ t-r≤d := by
  simp [test] at * <;> grind

theorem boundary (r d t k : Nat) (_q : r<t) :
    test (r+k) d (t+k) ↔ test r d t := by
  simp [test] at * <;> grind

end Talmud.ForgottenGraceTravel
