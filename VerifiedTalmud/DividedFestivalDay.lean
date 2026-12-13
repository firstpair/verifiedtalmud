import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 5a:20. Rabbi Yose argues that a divided day of removal cannot be the festival day itself.
MODEL: Place the start of the festival at f and model the division by two equal positive integral intervals beginning at d. Require the permissive interval to end by f because leaven is forbidden throughout the festival. No clock times are inferred.
-/
namespace Talmud.DividedFestivalDay
open Catalog

def test (v : Person) (d h f : Nat) := v=«rabbi-yose-b-chalafta» ∧ (0<h ∧ d+h≤f)

theorem criterion (d h f : Nat) (q : test «rabbi-yose-b-chalafta» d h f) :
    d<f ∧ ¬test «rabbi-yose-b-chalafta» f h f ∧ h≤f-d := by
  simp [test] at * <;> grind

theorem boundary (d h f : Nat) (q : d+2*h=f) (p : 0<h) :
    test «rabbi-yose-b-chalafta» d h f ∧ (∀ k : Nat, test «rabbi-yose-b-chalafta» (d+k) h f ↔ k≤h) := by
  simp [test] at * <;> grind

end Talmud.DividedFestivalDay
