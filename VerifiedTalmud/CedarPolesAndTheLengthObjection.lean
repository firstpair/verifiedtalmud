import VerifiedTalmud.Catalog
/-! 3a:14–15. Both objects are long. Any classifier taking only that common value returns the same answer for the cedar and the sukkah. The valuable cedar attracts notice through publicity. Model a comparison case without that publicity, regardless of its value. -/
namespace Talmud.CedarPolesAndTheLengthObjection
open Catalog

def paragraph14 : List String := ["ומ\"ד", "פסקי", "דארזא", "מ\"ט", "משום", "דנפיש", "משכיה", "והא", "סוכה", "דנפיש", "משכיה", "וקאמרי", "רבנן", "דלא"]
def paragraph15 : List String := ["אלא", "כיון", "דקא", "חשיב", "אית", "ליה", "קלא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev lengthOnly140 (long : Bool) := long
abbrev noticed140 (valuable publicized : Bool) := valuable && publicized

theorem textualCase  :
    ((words.drop 4).take 3 = ["משום", "דנפיש", "משכיה"] ∧
     (words.drop 7).take 7 = ["והא", "סוכה", "דנפיש", "משכיה", "וקאמרי", "רבנן", "דלא"]) ∧
    (¬ ∃ f : Bool → Bool, f (lengthOnly140 true) = true ∧ f true = false) := by
  refine ⟨by decide, ?_⟩
  simp [lengthOnly140]

theorem consequence (v : Bool) :
    ((words.drop 14).take 7 = ["אלא", "כיון", "דקא", "חשיב", "אית", "ליה", "קלא:"]) ∧
    (noticed140 true true ≠ noticed140 v false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CedarPolesAndTheLengthObjection
