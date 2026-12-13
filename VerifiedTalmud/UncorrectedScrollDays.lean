import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 19b:4. Rabbi Ammi gives a thirty-day limit on retaining an uncorrected book.
MODEL: Count elapsed whole days inclusively through thirty. Keep the text uncorrected throughout and exclude other prohibitions.
-/
namespace Talmud.UncorrectedScrollDays
open Catalog

def test (v : Person) (s t : Nat) := v=«rabbi-ammi» ∧ (s≤t ∧ t-s≤30)

theorem criterion (s t d : Nat) (q : test «rabbi-ammi» s t) :
    ¬test «rabbi-ammi» s (t+d) ↔ 30-(t-s)<d := by
  simp [test] at * <;> omega

theorem boundary (s t u : Nat) (q : test «rabbi-ammi» s t) (r : test «rabbi-ammi» t u) :
    test «rabbi-ammi» s u ↔ (t-s)+(u-t)≤30 := by
  simp [test] at * <;> omega

end Talmud.UncorrectedScrollDays
