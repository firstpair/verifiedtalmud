import VerifiedTalmud.Catalog
/-! 5a:12. The initial resolution places complete rejection of the Torah in the excluded class. Further individual exclusions cannot change that case. Take a single transgression outside any further exceptions. The final clause creates another question in 5a:13, so this result is limited to the first reconciliation. -/
namespace Talmud.ScopeOfTheTransgression
open Catalog

def words : List String := ["הא", "לא", "קשיא", "רישא", "מומר", "לכל", "התורה", "כולה", "מציעתא", "מומר", "לדבר", "אחד"]

def context5ap11 : List String := ["הא", "גופא", "קשיא", "אמרת", "מכם", "ולא", "כולכם", "להוציא", "את", "המומר", "והדר", "תני", "מקבלין", "קרבנות", "מפושעי", "ישראל"]
inductive Scope where
  | single | universal
  deriving DecidableEq
def accepts (scope : Scope) (explicitException : Bool) :=
  decide (scope = .single) && !explicitException

theorem textualCase (exceptionCase : Bool) :
    ((words.drop 0).take 8 = ["הא", "לא", "קשיא", "רישא", "מומר", "לכל", "התורה", "כולה"]) ∧
    ((context5ap11.drop 7).take 9 = ["להוציא", "את", "המומר", "והדר", "תני", "מקבלין", "קרבנות", "מפושעי", "ישראל"] ∧ (accepts .universal exceptionCase = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases exceptionCase <;> decide

theorem consequence (scope : Scope) :
    ((words.drop 8).take 4 = ["מציעתא", "מומר", "לדבר", "אחד"]) ∧
    ((context5ap11.drop 7).take 9 = ["להוציא", "את", "המומר", "והדר", "תני", "מקבלין", "קרבנות", "מפושעי", "ישראל"] ∧ (accepts scope false = true ↔ scope = .single)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases scope <;> decide

end Talmud.ScopeOfTheTransgression
