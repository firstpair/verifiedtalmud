import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 13:7:2. Rabbi Hiyya’s first case requires waiting for maturity, explained by Rabbi Meir’s bar on immediate release.
MODEL: Model the timing hurdle alone. Take m as the first qualifying maturity date, d the earlier death and t a candidate date for release. Other eligibility is assumed.
-/
namespace Talmud.WaitingForMaturity
open Catalog

def test (v w : Person) (d m t : Nat) := v=«rabbi-chiyya» ∧ w=«rabbi-meir» ∧ (d<m ∧ m≤t)

theorem criterion (d m x : Nat) (q : d<m) :
    test «rabbi-chiyya» «rabbi-meir» d m (d+x) ↔ m-d≤x := by
  simp [test,«rabbi-chiyya»,«rabbi-meir»] at * <;> grind

theorem boundary (d m t n : Nat) (q : test «rabbi-chiyya» «rabbi-meir» d m t) (h : d<n) (k : ¬test «rabbi-chiyya» «rabbi-meir» d n t) :
    m<n ∧ t-d<n-d := by
  simp [test,«rabbi-chiyya»,«rabbi-meir»] at * <;> grind

end Talmud.WaitingForMaturity
