import VerifiedTalmud.Catalog
/-! 12a:3–4. Hold two posts fixed. If the phrase about sealing cannot refer to posts alone, the suggested explanation requires a beam. Once the posts themselves can motivate the wording, the question is compatible with either position on the beam. -/
namespace Talmud.ClosingAnAlleyWithSidePosts
open Catalog

def paragraph3 : List String := ["קתני", "מיהת", "וכי", "לסותמו", "אני", "צריך", "אי", "אמרת", "בשלמא", "לחיין", "וקורה", "משום", "הכי", "אמר", "וכי", "לסותמו", "אני", "צריך", "אלא", "אי", "אמרת", "לחיין", "בלא", "קורה", "מאי", "לסותמו"]
def paragraph4 : List String := ["הכי", "קאמר", "וכי", "לסותמו", "בלחיין", "אני", "צריך"]

def words : List String := paragraph3 ++ paragraph4
abbrev explains145 (beam postsReading : Bool) := beam || postsReading

theorem textualCase  :
    ((words.drop 2).take 4 = ["וכי", "לסותמו", "אני", "צריך"] ∧
     (words.drop 9).take 2 = ["לחיין", "וקורה"] ∧
     (words.drop 21).take 3 = ["לחיין", "בלא", "קורה"]) ∧
    (explains145 true false = true ∧ explains145 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 26).take 7 = ["הכי", "קאמר", "וכי", "לסותמו", "בלחיין", "אני", "צריך"]) ∧
    (explains145 b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ClosingAnAlleyWithSidePosts
