import VerifiedTalmud.Catalog
/-! 79b:14–15. Five: an unfit kingdom, Media, Greece, the building of the Temple and its destruction. If she remarried on it she leaves both and needs a bill from each; the flags mark the wrong detail and the remarriage. -/
namespace Talmud.DatedByMediaOrGreece
open Catalog

def paragraph14 : List String := ["מתני׳", "כתב", "לשום", "מלכות", "שאינה", "הוגנת", "לשום", "מלכות", "מדי", "לשום", "מלכות", "יון", "לבנין", "הבית", "לחורבן", "הבית", "היה"]
def paragraph15 : List String := ["במזרח", "וכתב", "במערב", "במערב", "וכתב", "במזרח", "תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"]

def words : List String := paragraph14 ++ paragraph15
abbrev badEras : List String := ["an unfit kingdom", "Media", "Greece", "the building of the Temple", "the destruction of the Temple"]
abbrev leavesBoth (detailWrong remarried : Bool) : Bool := detailWrong && remarried

theorem textualCase  :
    ((words.drop 6).take 6 = ["לשום", "מלכות", "מדי", "לשום", "מלכות", "יון"]) ∧
    (badEras.length = 5 ∧ "Greece" ∈ badEras) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 23).take 7 = ["תצא", "מזה", "ומזה", "וצריכה", "גט", "מזה", "ומזה"]) ∧
    (leavesBoth true true = true ∧ leavesBoth w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DatedByMediaOrGreece
