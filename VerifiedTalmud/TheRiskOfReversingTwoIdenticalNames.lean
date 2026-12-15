import VerifiedTalmud.Catalog
/-! 173a:10–13. Model the particular risk of unilateral drafting followed by a reversal of creditor and debtor. The two men bear the same illustrative name. Requiring the creditor to attend blocks this scenario. The model leaves other objections to the document open. -/
namespace Talmud.TheRiskOfReversingTwoIdenticalNames
open Catalog

def paragraph10 : List String := ["ואלא", "הא", "דתניא", "כשם", "שמוציאין", "הן", "שטר", "חוב", "על", "אחרים", "כך", "מוציאין", "זה", "על", "זה", "במאי", "קמיפלגי"]
def paragraph11 : List String := ["בכותבין", "שטר", "ללוה", "ואע\"פ", "שאין", "מלוה", "עמו", "קמיפלגי"]
def paragraph12 : List String := ["תנא", "דידן", "סבר", "כותבין", "שטר", "ללוה", "ואף", "על", "פי", "שאין", "מלוה", "עמו", "זימנין", "דאזיל", "לגבי", "ספרא", "וסהדי", "ואמר", "להו", "כתבו", "לי", "שטרא", "דבעינן", "למיזף", "מיוסף", "בן", "שמעון", "חברי", "ובתר", "דכתבי", "וחתמי", "ליה", "נקיטא", "ליה", "ואמר", "ליה", "הב", "לי", "מאה", "דיזפת", "מינאי"]
def paragraph13 : List String := ["תנא", "ברא", "סבר", "אין", "כותבין", "שטר", "ללוה", "עד", "שיהא", "מלוה", "עמו:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev canReverse (sameName requiresBoth : Bool) := sameName && !requiresBoth

theorem textualCase (same : Bool) :
    ((words.drop 10).take 5 = ["כך", "מוציאין", "זה", "על", "זה"] ∧
     (words.drop 17).take 8 = ["בכותבין", "שטר", "ללוה", "ואע\"פ", "שאין", "מלוה", "עמו", "קמיפלגי"]) ∧
    (canReverse same false ≠ canReverse same true ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem consequence (p : Bool) :
    ((words.drop 49).take 4 = ["מיוסף", "בן", "שמעון", "חברי"] ∧
     (words.drop 61).take 5 = ["הב", "לי", "מאה", "דיזפת", "מינאי"] ∧
     (words.drop 69).take 8 = ["אין", "כותבין", "שטר", "ללוה", "עד", "שיהא", "מלוה", "עמו:"]) ∧
    (canReverse true p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheRiskOfReversingTwoIdenticalNames
