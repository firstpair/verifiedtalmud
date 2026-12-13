import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 7:1:1. Rabbi Yohanan ben Matia urges express limitation of the meal promise before work begins.
MODEL: Compare the time of the qualifying message with the start of work, without setting a price for an unlimited promise.
-/
namespace Talmud.MealPromiseCutoff
open Catalog

def test (v : Person) (q s : Nat) := v=«rabbi-yochanan-b-matia» ∧ (q<s)

theorem criterion (q s k : Nat) (h : test «rabbi-yochanan-b-matia» q s) :
    test «rabbi-yochanan-b-matia» (q+k) s ↔ k<s-q := by
  simp [test] at * <;> grind

theorem boundary (q s k : Nat) (h : ¬test «rabbi-yochanan-b-matia» q s) :
    test «rabbi-yochanan-b-matia» q (s+k) ↔ q-s<k := by
  simp [test] at * <;> grind

end Talmud.MealPromiseCutoff
