import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 104a:9-10. Rabbi Yoḥanan the Cobbler and Rabbi Shimon accept a deficient panel. Rav Naḥman rejects following that pair.
MODEL: Model two judges, three with one disqualification and three qualified. Exclude the separate private incident and sole-judge debate.
-/
namespace Talmud.ReducedPanel
open Catalog

def test (v : Person) (size disqualified : Nat) := size-disqualified≥(if v=«rav-nachman-b-yaakov» then 3 else 2)

theorem coincidence (n d : Nat) :
    (test «rabbi-yohanan-hasandlar» n d ↔ test «shimon-bar-yochai» n d) ∧ ((test «rabbi-yohanan-hasandlar» n d ∧ ¬test «rav-nachman-b-yaakov» n d) ↔ n=d+2) := by
  simp [test,«rabbi-yohanan-hasandlar»,«shimon-bar-yochai»,«rav-nachman-b-yaakov»] at * <;> omega

theorem substitution (n d : Nat) :
    (test «rabbi-yohanan-hasandlar» (n+1) (d+1) ↔ test «rabbi-yohanan-hasandlar» n d) ∧ (test «rav-nachman-b-yaakov» (n+1) (d+1) ↔ test «rav-nachman-b-yaakov» n d) := by
  simp [test,«rabbi-yohanan-hasandlar»,«rav-nachman-b-yaakov»] at * <;> omega

end Talmud.ReducedPanel
