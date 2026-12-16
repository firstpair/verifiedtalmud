import VerifiedTalmud.Catalog
/-! 61b:4. Read the clause as stated here. With no qualifying visit the remaining route requires continuous guarding. An appointed watcher’s qualifying visit supplies the alternative to constant attendance. No inference about the precise schedule is needed. -/
namespace Talmud.TwoFormsOfGuardingInTheSagesClause
open Catalog

def words : List String := ["וחכמים", "אוסרין", "עד", "שיהא", "שומר", "יושב", "ומשמר", "או", "עד", "שיבא", "ממונה", "הבא", "לקיצין"]

abbrev guarded124 (continuous appointed : Bool) := continuous || appointed

theorem textualCase (c : Bool) :
    ((words.drop 0).take 7 = ["וחכמים", "אוסרין", "עד", "שיהא", "שומר", "יושב", "ומשמר"]) ∧
    (guarded124 c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 7).take 6 = ["או", "עד", "שיבא", "ממונה", "הבא", "לקיצין"]) ∧
    (guarded124 c true ≠ guarded124 c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoFormsOfGuardingInTheSagesClause
