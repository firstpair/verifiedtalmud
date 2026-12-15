import VerifiedTalmud.Catalog
/-! 23b:7. Compare immediate access to bread with the delay involved in using money. Hold the prayer about the neighbors independent of this account. Code the two features as giving immediate help and praying for repentance. In the narrative both favor the wife. Vary them to distinguish the explanations. -/
namespace Talmud.TwoReasonsForTheCloudsComingFirst
open Catalog

def words : List String := ["ומאי", "טעמא", "קדים", "סלוק", "ענני", "מהך", "זויתא", "דהוות", "קיימא", "דביתהו", "דמר", "לעננא", "דידיה", "משום", "דאיתתא", "שכיחא", "בביתא", "ויהבא", "ריפתא", "לעניי", "ומקרבא", "הנייתה", "[ואנא", "יהיבנא]", "זוזא", "ולא", "מקרבא", "הנייתיה", "אי", "נמי", "הנהו", "ביריוני", "דהוו", "בשיבבותן", "[אנא]", "בעי", "רחמי", "דלימותו", "והיא", "בעיא", "רחמי", "דליהדרו", "בתיובתא", "[ואהדרו]"]

abbrev priority (aidExplanation bread repentance : Bool) := if aidExplanation then bread else repentance

theorem textualCase (r : Bool) :
    ((words.drop 17).take 5 = ["ויהבא", "ריפתא", "לעניי", "ומקרבא", "הנייתה"] ∧
     (words.drop 24).take 4 = ["זוזא", "ולא", "מקרבא", "הנייתיה"]) ∧
    (priority true true r = true ∧ priority true false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b r : Bool) :
    ((words.drop 28).take 2 = ["אי", "נמי"] ∧
     (words.drop 38).take 6 = ["והיא", "בעיא", "רחמי", "דליהדרו", "בתיובתא", "[ואהדרו]"]) ∧
    (priority true b r ≠ priority false b r ↔ b ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases r <;> decide

end Talmud.TwoReasonsForTheCloudsComingFirst
