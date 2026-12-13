import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:10:3. Rabbi Yehuda ben Bava’s final account and the sages’ review isolate the goat as the sole exception.
MODEL: Compare two reviews of deeds, each finding exactly one exception. Count shared exceptions and findings unique to either review.
-/
namespace Talmud.SoleExceptionReview
open Catalog

def test (v : Person) (s x y : Nat) := v=«rabbi-yehudah-b-bava» ∧ (s+x=1 ∧ s+y=1)

theorem criterion (s x y : Nat) (h : test «rabbi-yehudah-b-bava» s x y) :
    x=y ∧ (s=1 ↔ x+y=0) := by
  simp [test] at * <;> grind

theorem boundary (s x y : Nat) (h : test «rabbi-yehudah-b-bava» s x y) :
    (s+x+y=2 ↔ s=0) ∧ s+x+y≤2 := by
  simp [test] at * <;> grind

end Talmud.SoleExceptionReview
