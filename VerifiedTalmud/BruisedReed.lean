import VerifiedTalmud.Catalog
/-! 93b:1. A bruised reed; the flag says whether the support is bruised. Trusting a bruised reed. -/
namespace Talmud.BruisedReed
open Catalog

def words : List String := ["אלא", "לאו", "כי", "האי", "גוונא", "אמר", "ליה", "והא", "אקריון", "בחלמא", "קנה", "רצוץ", "מאי", "לאו", "הכי", "קאמרי", "לי", "(מלכים", "ב", "יח,", "כא)", "הנה", "בטחת", "לך", "על", "משענת", "הקנה", "הרצוץ", "הזה"]

abbrev trusted2935 (bruised : Bool) : Bool := !bruised

theorem textualCase  :
    ((words.drop 7).take 5 = ["והא", "אקריון", "בחלמא", "קנה", "רצוץ"]) ∧
    (trusted2935 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 8 = ["הנה", "בטחת", "לך", "על", "משענת", "הקנה", "הרצוץ", "הזה"]) ∧
    (trusted2935 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BruisedReed
