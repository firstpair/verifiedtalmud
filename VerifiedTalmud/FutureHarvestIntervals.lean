import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 6:2:6. Rabbi Yehuda gives one month for grain and two for fruit. Rabbi Yose invokes Joel for fifteen days for grain and gives one month for fruit.
MODEL: Use a common month length parameter rather than silently setting a month to thirty days. Compare elapsed days only in these homiletic projections.
-/
namespace Talmud.FutureHarvestIntervals
open Catalog

def test (v : Person) (month grain fruit : Nat) := 15<month ∧ (v=«rabbi-yehudah-b-ilai» ∧ grain=month ∧ fruit=2*month ∨ v=«rabbi-yose-b-chalafta» ∧ grain=15 ∧ fruit=month)

theorem criterion (m a b c d : Nat) (h : test «rabbi-yehudah-b-ilai» m a b) (k : test «rabbi-yose-b-chalafta» m c d) :
    c<a ∧ a=d ∧ b=2*d := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (m a b c d : Nat) (h : test «rabbi-yehudah-b-ilai» m a b) (k : test «rabbi-yose-b-chalafta» m c d) :
    (a=2*c ∧ b=2*d) ↔ m=30 := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.FutureHarvestIntervals
