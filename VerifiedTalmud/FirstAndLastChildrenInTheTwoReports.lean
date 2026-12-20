import VerifiedTalmud.Catalog
/-! 92a:15, 92a:16. In the first clause it is the earlier order of deaths that was reported incorrectly. Model a correction with no intervening death, holding other conditions fixed. The comparison here is with a husband who was alive when the second marriage began and died subsequently. In that clause alone the intervening death changes the result. -/
namespace Talmud.FirstAndLastChildrenInTheTwoReports
open Catalog

def paragraph15 : List String := ["גמ׳", "מאי", "ראשון", "ומאי", "אחרון", "אילימא", "ראשון", "לפני", "שמועה", "ואחרון", "לאחר", "שמועה", "ליתני", "הולד", "ממזר"]
def paragraph16 : List String := ["משום", "דקבעי", "למיתני", "סיפא", "אמרו", "לה", "מת", "בעליך", "ונשאת", "ואח\"כ", "א\"ל", "קיים", "היה", "ומת", "הראשון", "ממזר", "והאחרון", "אינו", "ממזר", "תנא", "נמי", "רישא", "ראשון", "ואחרון", "ממזר"]
def context92ap12 : List String := ["מתני׳", "האשה", "שהלך", "בעלה", "ובנה", "למדינת", "הים", "ובאו", "ואמרו", "לה", "מת", "בעליך", "ואח\"כ", "מת", "בנך", "ונשאת", "ואחר", "כך", "אמרו", "לה", "חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר"]
def context92ap13 : List String := ["אמרו", "לה", "מת", "בנך", "ואח\"כ", "מת", "בעליך", "ונתייבמה", "ואח\"כ", "אמרו", "לה", "חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר", "אמרו", "לה", "מת", "בעליך", "וניסת", "ואח\"כ", "אמרו", "לה", "קיים", "היה", "ומת", "תצא", "והולד", "ראשון", "ממזר", "והאחרון", "אינו", "ממזר"]
def words : List String := paragraph15 ++ paragraph16

def classified (actualDeath later : Bool) := !(actualDeath && later)

theorem newReportOnly (later : Bool) :
    ((context92ap12.drop 12).take 3 = ["ואח\"כ", "מת", "בנך"] ∧
     (words.drop 5).take 7 = ["אילימא", "ראשון", "לפני", "שמועה", "ואחרון", "לאחר", "שמועה"]) ∧
    (classified false later = true ∧ classified false later = classified false (!later)) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem parallelWording (died : Bool) :
    ((context92ap13.drop 27).take 10 = ["קיים", "היה", "ומת", "תצא", "והולד", "ראשון", "ממזר", "והאחרון", "אינו", "ממזר"] ∧
     (words.drop 29).take 5 = ["הראשון", "ממזר", "והאחרון", "אינו", "ממזר"]) ∧
    (classified died true ≠ classified died false ↔ died = true) := by
  refine ⟨by decide, ?_⟩
  cases died <;> decide

end Talmud.FirstAndLastChildrenInTheTwoReports
