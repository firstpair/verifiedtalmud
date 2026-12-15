import VerifiedTalmud.Catalog
/-! 115a:5–7. Record eating and other benefit in order. The proposal permits only the latter for mixed field seeds. Track the resulting produce separately from the prohibited act of mixing. Keep the vineyard restriction fixed. -/
namespace Talmud.TheProduceOfMixedSeedsAndTheAnimalAnalogy
open Catalog

def paragraph5 : List String := ["כלאי", "זרעים", "ליתסרו", "דהא", "תיעבתי", "לך", "הוא", "מדגלי", "רחמנא", "גבי", "כלאי", "הכרם", "(דברים", "כב,", "ט)", "פן", "תקדש", "פן", "תוקד", "אש", "מכלל", "דכלאי", "זרעים", "שרו"]
def paragraph6 : List String := ["ואימא", "כלאי", "כרם", "אסורין", "בין", "באכילה", "בין", "בהנאה", "כלאי", "זרעים", "באכילה", "אסירי", "בהנאה", "שרו", "איתקוש", "לכלאי", "בהמה", "דכתיב", "(ויקרא", "יט,", "יט)", "בהמתך", "לא", "תרביע", "כלאים", "שדך", "לא", "תזרע", "כלאים", "מה", "בהמתך", "היוצא", "ממנה", "מותרת", "אף", "שדך", "היוצא", "ממנו", "מותר"]
def paragraph7 : List String := ["וכלאי", "בהמה", "גופייהו", "מנא", "לן", "מדאסר", "רחמנא", "כלאים", "לגבוה", "מכלל", "דלהדיוט", "שרי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev proposed (vineyard : Bool) := (false,!vineyard)
abbrev ordinaryUse (vineyard : Bool) := (!vineyard,!vineyard)

theorem textualCase  :
    ((words.drop 24).take 14 = ["ואימא", "כלאי", "כרם", "אסורין", "בין", "באכילה", "בין", "בהנאה", "כלאי", "זרעים", "באכילה", "אסירי", "בהנאה", "שרו"]) ∧
    (proposed true = (false,false) ∧ proposed false = (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    ((words.drop 53).take 10 = ["מה", "בהמתך", "היוצא", "ממנה", "מותרת", "אף", "שדך", "היוצא", "ממנו", "מותר"] ∧
     (words.drop 72).take 3 = ["מכלל", "דלהדיוט", "שרי"]) ∧
    ((proposed v ≠ ordinaryUse v ↔ v = false) ∧ (proposed v).2 = (ordinaryUse v).2) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheProduceOfMixedSeedsAndTheAnimalAnalogy
