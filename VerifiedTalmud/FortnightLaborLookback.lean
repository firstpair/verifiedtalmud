import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 36b:3. Rabbi Yose and Rabbi Shimon give a two-week maximum.
MODEL: Compare their ceiling to Rabbi Yehuda’s month with length m and e days elapsed. Count a lookback measured in full days from the same starting point in that month under the alternative reading.
-/
namespace Talmud.FortnightLaborLookback
open Catalog

def test (v w : Person) (d : Nat) := v=«rabbi-yose-b-chalafta» ∧ w=«shimon-bar-yochai» ∧ (d≤14)

theorem criterion (d e : Nat) :
    test «rabbi-yose-b-chalafta» «shimon-bar-yochai» d ∧ ¬test «rabbi-yose-b-chalafta» «shimon-bar-yochai» (d+e) ↔ d≤14 ∧ 14-d<e := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (m e : Nat) (p : e≤m) (q : 14<e) :
    ¬test «rabbi-yose-b-chalafta» «shimon-bar-yochai» e ∧ test «rabbi-yose-b-chalafta» «shimon-bar-yochai» (e-14) ↔ e≤min 28 m := by
  simp [test,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.FortnightLaborLookback
