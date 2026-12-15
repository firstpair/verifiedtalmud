import VerifiedTalmud.Catalog
/-! 48b:9. Hold the unspecified terms fixed. The argument treats payment as genuine acquisition for land. The alternative effect captures the stated consequence of reneging. It does not extend full title to the whole movable purchase. -/
namespace Talmud.DownPaymentAndFullAcquisition
open Catalog

def words : List String := ["לא", "מטלטלין", "בדסתמא", "לא", "קני", "ומאי", "שנא", "קרקע", "דבכספא", "קני", "ליה", "ממש", "קני", "ליה", "לכולה", "מטלטלי", "דלא", "קני", "אלא", "לקבולי", "מי", "שפרע", "לא", "קני", "ליה", "כוליה"]

abbrev effect76 (land : Bool) := if land then "whole purchase" else "retraction sanction"

theorem textualCase (l : Bool) :
    ((words.drop 7).take 8 = ["קרקע", "דבכספא", "קני", "ליה", "ממש", "קני", "ליה", "לכולה"]) ∧
    (effect76 l = "whole purchase" ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    ((words.drop 15).take 11 = ["מטלטלי", "דלא", "קני", "אלא", "לקבולי", "מי", "שפרע", "לא", "קני", "ליה", "כוליה"]) ∧
    ((effect76 l = "retraction sanction" ↔ l = false) ∧ (effect76 l = "retraction sanction" → effect76 l ≠ "whole purchase")) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DownPaymentAndFullAcquisition
