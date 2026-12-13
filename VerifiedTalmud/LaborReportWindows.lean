import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 83a:8. Rabbi Meir gives forty or fifty days while Rabbi Yose and Rabbi Shimon give at most two weeks.
MODEL: Compare elapsed-day bounds only, using seven days per week and a flag for the longer Meir figure. Do not choose between his numbers or convert Rabbi Judah’s month into days.
-/
namespace Talmud.LaborReportWindows
open Catalog

def test (v : Person) (b : Prop) (d : Nat) := v=«rabbi-meir» ∧ (b ∧ d≤50 ∨ ¬b ∧ d≤40) ∨ (v=«rabbi-yose-b-chalafta» ∨ v=«shimon-bar-yochai») ∧ d≤14

theorem criterion (d : Nat) :
    test «rabbi-meir» False d ∧ ¬test «rabbi-yose-b-chalafta» False d ↔ 14<d ∧ d≤40 := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (d : Nat) :
    test «rabbi-meir» True d ∧ ¬test «rabbi-meir» False d ↔ 40<d ∧ d≤50 ∧ ¬test «shimon-bar-yochai» True d := by
  simp [test,«rabbi-meir»,«rabbi-yose-b-chalafta»,«shimon-bar-yochai»] at * <;> grind

end Talmud.LaborReportWindows
