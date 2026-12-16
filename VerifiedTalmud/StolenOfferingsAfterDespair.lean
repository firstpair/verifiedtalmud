import VerifiedTalmud.Catalog
/-! 30a:1–2. Model Malachi’s juxtaposition as a continuing bar for stolen offerings. Under this argument the bar applies under either ownership status. Assume the passage’s acquisition premise after despair. The two tests diverge for a stolen offering precisely once ownership is conceded. -/
namespace Talmud.StolenOfferingsAfterDespair
open Catalog

def paragraph1 : List String := ["משום", "דהוה", "ליה", "מצוה", "הבאה", "בעבירה", "שנאמר", "(מלאכי", "א,", "יג)", "והבאתם", "גזול", "ואת", "הפסח", "ואת", "החולה", "גזול", "דומיא", "דפסח", "מה", "פסח", "לית", "ליה", "תקנתא", "אף", "גזול", "לית", "ליה", "תקנתא", "לא", "שנא", "לפני", "יאוש", "ולא", "שנא", "לאחר", "יאוש"]
def paragraph2 : List String := ["בשלמא", "לפני", "יאוש", "(ויקרא", "א,", "ב)", "אדם", "כי", "יקריב", "מכם", "אמר", "רחמנא", "ולאו", "דידיה", "הוא", "אלא", "לאחר", "יאוש", "הא", "קנייה", "ביאוש", "אלא", "לאו", "משום", "דהוה", "ליה", "מצוה", "הבאה", "בעבירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev passes290 (owned stolen : Bool) := owned && !stolen

def inPassage (p : Person) : Bool :=
  if p = «malachi» then decide ((words.drop 7).take 1 = ["(מלאכי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «malachi» = true ∧
     (words.drop 10).take 4 = ["והבאתם", "גזול", "ואת", "הפסח"] ∧
     (words.drop 29).take 8 = ["לא", "שנא", "לפני", "יאוש", "ולא", "שנא", "לאחר", "יאוש"]) ∧
    (passes290 o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «malachi» = true ∧
     (words.drop 52).take 6 = ["אלא", "לאחר", "יאוש", "הא", "קנייה", "ביאוש"] ∧
     (words.drop 63).take 3 = ["מצוה", "הבאה", "בעבירה"]) ∧
    (passes290 o true ≠ o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StolenOfferingsAfterDespair
