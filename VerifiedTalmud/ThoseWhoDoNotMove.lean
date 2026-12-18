import VerifiedTalmud.Catalog
/-! 43a:8. Four kinds. From “whom he has taken”. -/
namespace Talmud.ThoseWhoDoNotMove
open Catalog

def words : List String := ["אלו", "שאין", "זזין", "ממקומן", "בנה", "בית", "וחנכו", "נטע", "כרם", "וחללו", "הנושא", "את", "ארוסתו", "הכונס", "את", "יבמתו", "שנא'", "(דברים", "כד,", "ה)", "נקי", "יהיה", "לביתו", "שנה", "אחת", "לביתו", "זה", "ביתו", "יהיה", "זה", "כרמו", "ושמח", "את", "אשתו", "זו", "אשתו", "אשר", "לקח", "להביא", "את", "יבמתו", "אין", "מספיקין", "(להם)", "מים", "ומזון", "ואין", "מתקנין", "את", "הדרכים"]

abbrev exempt2579 : List String := ["house","vineyard","betrothed","yevama"]

theorem textualCase  :
    ((words.drop 0).take 16 = ["אלו", "שאין", "זזין", "ממקומן", "בנה", "בית", "וחנכו", "נטע", "כרם", "וחללו", "הנושא", "את", "ארוסתו", "הכונס", "את", "יבמתו"]) ∧
    (exempt2579.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 5 = ["אשר", "לקח", "להביא", "את", "יבמתו"]) ∧
    (exempt2579.getLast? = some "yevama") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoseWhoDoNotMove
