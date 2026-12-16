import VerifiedTalmud.Catalog
/-! 95a:23. Use elapsed time in a single unit and assume discovery before nightfall. Guarding through the remaining interval leads to the same endpoint for tied and wrapped groups. For two discovery times before the same nightfall, the earlier finder waits exactly the difference longer. -/
namespace Talmud.GuardingBundledTefillinUntilDark
open Catalog

def words : List String := ["מצאן", "צבתים", "או", "כריכות", "מחשיך", "עליהן", "ומביאן"]

abbrev wait168 (found dark : Nat) := dark - found
abbrev bring168 (found dark : Nat) := found + wait168 found dark

theorem textualCase (f d : Nat) :
    ((words.drop 0).take 7 = ["מצאן", "צבתים", "או", "כריכות", "מחשיך", "עליהן", "ומביאן"]) ∧
    (f ≤ d → bring168 f d = d) := by
  refine ⟨by decide, ?_⟩
  unfold bring168 wait168
  omega

theorem consequence (a b d : Nat) :
    ((words.drop 4).take 3 = ["מחשיך", "עליהן", "ומביאן"]) ∧
    (a ≤ b → b ≤ d → wait168 a d = wait168 b d + (b-a)) := by
  refine ⟨by decide, ?_⟩
  unfold wait168
  omega

end Talmud.GuardingBundledTefillinUntilDark
