import VerifiedTalmud.Catalog
/-! 54b:5–7. Number the original zero and the first exchange one. Compare the expansive reading with the restriction on a second exchange. Model the express limitation and the refusal to generalize from two texts as alternative arguments about proceeds. -/
namespace Talmud.ASecondExchangeAndTheScopeOfIt
open Catalog

def paragraph5 : List String := ["מ\"ט", "דמ\"ד", "חליפי", "חליפין", "אסורין", "אמר", "קרא", "(דברים", "ז,", "כו)", "והיית", "חרם", "כמוהו", "כל", "שאתה", "מהיה", "ממנו", "הרי", "הוא", "כמוהו", "ואידך", "אמר", "קרא", "הוא", "הוא", "ולא", "חליפי", "חליפין"]
def paragraph6 : List String := ["ואידך", "ההוא", "מיבעי", "ליה", "למעוטי", "ערלה", "וכלאי", "הכרם", "שאם", "מכרן", "וקידש", "בדמיהן", "מקודשת"]
def paragraph7 : List String := ["ואידך", "ערלה", "וכלאי", "הכרם", "לא", "צריכי", "מיעוטא", "דהויא", "להו", "עבודת", "כוכבים", "ושביעית", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev barred (recursiveRule : Bool) (depth : Nat) := recursiveRule = true ∨ depth ≤ 1
abbrev excluded (explicitLimit noGeneralization : Bool) := explicitLimit || noGeneralization

theorem textualCase  :
    ((words.drop 13).take 7 = ["כל", "שאתה", "מהיה", "ממנו", "הרי", "הוא", "כמוהו"] ∧
     (words.drop 24).take 4 = ["הוא", "ולא", "חליפי", "חליפין"]) ∧
    (barred true 1 ∧ barred false 1 ∧ barred true 2 ∧ ¬ barred false 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["למעוטי", "ערלה", "וכלאי", "הכרם"] ∧
     (words.drop 58).take 6 = ["שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (excluded true false = true ∧ excluded false true = true ∧ excluded false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ASecondExchangeAndTheScopeOfIt
