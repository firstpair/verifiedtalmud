import VerifiedTalmud.Catalog
/-! 36a:10–12. The first flag marks that permitted jugs would follow the rule for produce, the second that produce was already taught; with both the example would be redundant, so the jugs must be untithed. The first flag marks a great loss such as spoiled produce, the second a small loss such as drops in a jug; one might think only the first permits covering, so the mishna teaches that the small loss also does. -/
namespace Talmud.JugsUnderALeak
open Catalog

def paragraph10 : List String := ["תנן", "וכן", "כדי", "יין", "וכן", "כדי", "שמן", "הכא", "במאי", "עסקינן", "בטיבלא"]
def paragraph11 : List String := ["הכי", "נמי", "מסתברא", "דאי", "סלקא", "דעתך", "כדי", "יין", "וכדי", "שמן", "דהתירא", "הא", "תנא", "ליה", "רישא", "פירות"]
def paragraph12 : List String := ["כדי", "יין", "וכדי", "שמן", "אצטריכא", "ליה", "סלקא", "דעתך", "אמינא", "להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev redundantExample (sameRuleAsProduce alreadyTaught : Bool) := sameRuleAsProduce && alreadyTaught
abbrev coverPermitted (greatLoss smallLoss : Bool) := greatLoss || smallLoss

theorem textualCase (t : Bool) :
    ((words.drop 22).take 5 = ["הא", "תנא", "ליה", "רישא", "פירות"]) ∧
    (redundantExample true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (g : Bool) :
    ((words.drop 36).take 7 = ["להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו"]) ∧
    (coverPermitted g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.JugsUnderALeak
