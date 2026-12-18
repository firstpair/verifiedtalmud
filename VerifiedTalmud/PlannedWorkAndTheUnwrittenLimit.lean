import VerifiedTalmud.Catalog
/-! 10b:1. Use the aligned explanation of the compressed Hebrew. Distinguish an unintended act, an unintended result and a destructive result. Passing this test alone does not establish liability. The passage distinguishes the interpretive requirement from its express wording in the Sabbath laws. Hold the first and last conditions fixed. -/
namespace Talmud.PlannedWorkAndTheUnwrittenLimit
open Catalog

def words : List String := ["מלאכת", "מחשבת", "אסרה", "תורה", "ומלאכת", "מחשבת", "לא", "כתיבא:"]

abbrev planned1251 (intended resultIntended destructive : Bool) := intended && resultIntended && !destructive

theorem textualCase (a r d : Bool) :
    ((words.drop 0).take 4 = ["מלאכת", "מחשבת", "אסרה", "תורה"]) ∧
    (planned1251 a r d = false ↔ a = false ∨ r = false ∨ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> cases d <;> decide

theorem consequence (r : Bool) :
    ((words.drop 0).take 8 = ["מלאכת", "מחשבת", "אסרה", "תורה", "ומלאכת", "מחשבת", "לא", "כתיבא:"]) ∧
    (planned1251 true r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PlannedWorkAndTheUnwrittenLimit
