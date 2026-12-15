import VerifiedTalmud.Catalog
/-! 62b:12. Restrict the exception to the quarter-log case of blood discharged around death. Leave the numbered identity of Rav Kahana open. Following the aligned gloss, hold the absorption conditions fixed. Compare the special blood case with an ordinary impure liquid. -/
namespace Talmud.TheQuarterLogException
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "מקולי", "רביעיות", "שנו", "כאן", "שאני", "דם", "תבוסה", "דרבנן"]

abbrev exceptionHere (submission rabbinic : Bool) := submission && rabbinic
abbrev transmits (impure exceptional : Bool) := impure && !exceptional

theorem textualCase (r : Bool) :
    ((words.drop 3).take 4 = ["מקולי", "רביעיות", "שנו", "כאן"] ∧
     (words.drop 7).take 4 = ["שאני", "דם", "תבוסה", "דרבנן"]) ∧
    (exceptionHere false r = false ∧ exceptionHere true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Bool) :
    ((words.drop 7).take 4 = ["שאני", "דם", "תבוסה", "דרבנן"]) ∧
    (transmits i (exceptionHere true true) = false ∧ transmits i (exceptionHere false true) = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheQuarterLogException
