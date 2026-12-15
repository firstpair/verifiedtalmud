import VerifiedTalmud.Catalog
/-! 4b:7–8. In the cited divorce case, the pair records remarriage and lashes in that order. The first branch describes rectification by remarriage. The response singles out an additional priestly restriction. The two outcomes reverse in that branch, so the model does not extend it to ordinary cases. -/
namespace Talmud.TheAdditionalPriestlyRestriction
open Catalog

def paragraph7 : List String := ["והרי", "אונס", "דחד", "לאו", "וחד", "עשה", "ולא", "אתי", "חד", "עשה", "ועקר", "לאו", "דתניא", "אונס", "שגירש", "אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה", "ואם", "כהן", "הוא", "לוקה", "ואינו", "מחזיר"]
def paragraph8 : List String := ["כהנים", "קאמרת", "כהנים", "טעמא", "אחרינא", "הוא", "דרבי", "רחמנא", "קדושה", "יתירא"]

def words : List String := paragraph7 ++ paragraph8
abbrev outcome (priest : Bool) := (!priest,priest)

theorem textualCase  :
    ((words.drop 15).take 6 = ["אם", "ישראל", "הוא", "מחזיר", "ואינו", "לוקה"]) ∧
    (outcome false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 21).take 6 = ["ואם", "כהן", "הוא", "לוקה", "ואינו", "מחזיר"] ∧
     (words.drop 35).take 2 = ["קדושה", "יתירא"]) ∧
    (outcome true = (false,true) ∧ (outcome p).1 ≠ (outcome p).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheAdditionalPriestlyRestriction
