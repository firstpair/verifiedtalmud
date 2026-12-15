import VerifiedTalmud.Catalog
/-! 11a:14–17. Assume the remaining conditions for forgotten produce. Vary the location of the owner when forgetting. Both formulations prohibit taking. The second coordinate records the additional inference from returning. -/
namespace Talmud.TheExtraReturnVerbAndTownForgetting
open Catalog

def paragraph14 : List String := ["ממאי", "דלמא", "גזירת", "הכתוב", "היא", "דבשדה", "נהוי", "שכחה", "ובעיר", "לא", "נהוי", "שכחה"]
def paragraph15 : List String := ["אמר", "קרא", "(דברים", "כד,", "יט)", "לא", "תשוב", "לקחתו", "לרבות", "שכחת", "העיר"]
def paragraph16 : List String := ["האי", "מיבעי", "ליה", "ללאו"]
def paragraph17 : List String := ["אם", "כן", "נימא", "קרא", "לא", "תקחנו", "מאי", "לא", "תשוב", "לרבות", "שכחת", "העיר"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev included (field returnReading : Bool) := field || returnReading
abbrev results (returnReading : Bool) := (true, included false returnReading)

theorem textualCase (f : Bool) :
    ((words.drop 5).take 7 = ["דבשדה", "נהוי", "שכחה", "ובעיר", "לא", "נהוי", "שכחה"] ∧
     (words.drop 17).take 6 = ["לא", "תשוב", "לקחתו", "לרבות", "שכחת", "העיר"]) ∧
    ((included f false ≠ included f true) ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    ((words.drop 23).take 4 = ["האי", "מיבעי", "ליה", "ללאו"] ∧
     (words.drop 27).take 12 = ["אם", "כן", "נימא", "קרא", "לא", "תקחנו", "מאי", "לא", "תשוב", "לרבות", "שכחת", "העיר"]) ∧
    ((results r).1 = true ∧ (results r).2 = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheExtraReturnVerbAndTownForgetting
