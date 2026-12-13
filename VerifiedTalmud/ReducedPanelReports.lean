import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 104b:2. Rabbi Shimon and Rabbi Yohanan the Sandalmaker validate the reduced panel cases for halitza.
MODEL: Restrict to two qualified judges or three with one disqualification. Compute effective size without generalizing to every smaller panel or the prison narrative.
-/
namespace Talmud.ReducedPanelReports
open Catalog

def test (v w : Person) (n d : Nat) := v=«shimon-bar-yochai» ∧ w=«rabbi-yohanan-hasandlar» ∧ (n=2 ∧ d=0 ∨ n=3 ∧ d=1)

theorem criterion (n d : Nat) (h : test «shimon-bar-yochai» «rabbi-yohanan-hasandlar» n d) :
    d≤n ∧ n-d=2 := by
  simp [test,«shimon-bar-yochai»,«rabbi-yohanan-hasandlar»] at * <;> omega

theorem boundary (n d : Nat) (h : n≤3) :
    test «shimon-bar-yochai» «rabbi-yohanan-hasandlar» n d ↔ d+2=n := by
  simp [test,«shimon-bar-yochai»,«rabbi-yohanan-hasandlar»] at * <;> omega

end Talmud.ReducedPanelReports
