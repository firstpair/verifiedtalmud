import VerifiedTalmud.Catalog
/-! 27a:9. The proof invoked in the sukkah discussion establishes a positive duty to eat matza on the first night. None records the limits of the cited argument. It makes no separate claim here about a prohibition or duty on another day. -/
namespace Talmud.TheEveningCommandInTheMatzaAnalogy
open Catalog

def words : List String := ["והתם", "מנלן", "אמר", "קרא", "(שמות", "יב,", "יח)", "בערב", "תאכלו", "מצות", "הכתוב", "קבעו", "חובה:"]

abbrev included121 (firstNight : Bool) := if firstNight then some true else none

theorem textualCase  :
    ((words.drop 7).take 3 = ["בערב", "תאכלו", "מצות"] ∧
     (words.drop 10).take 3 = ["הכתוב", "קבעו", "חובה:"]) ∧
    (included121 true = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 10).take 3 = ["הכתוב", "קבעו", "חובה:"]) ∧
    (included121 n = none ↔ n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TheEveningCommandInTheMatzaAnalogy
