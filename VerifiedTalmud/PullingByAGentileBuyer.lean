import VerifiedTalmud.Catalog
/-! 71a:6–7. The flags mark that the Gentile pulled the wine, that he paid, and the view that pulling acquires for him. On Amemar’s view pulling alone gives him the wine. Rav told the wine sellers to take the money first and then measure: payment gives ownership whatever the measuring, which shows pulling alone does not. -/
namespace Talmud.PullingByAGentileBuyer
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "אמימר", "משיכה", "בעובד", "כוכבים", "קונה", "תדע", "דהני", "פרסאי", "משדרי", "פרדשני", "להדדי", "ולא", "הדרי", "בהו", "רב", "אשי", "אמר", "לעולם", "אימא", "לך", "משיכה", "בעובד", "כוכבים", "אינה", "קונה", "והאי", "דלא", "הדרי", "בהו", "דרמות", "רוחא", "הוא", "דנקיטא", "להו"]
def paragraph7 : List String := ["אמר", "רב", "אשי", "מנא", "אמינא", "לה", "מדאמר", "להו", "רב", "להנהו", "סבויתא", "כי", "כייליתו", "חמרא", "לעובדי", "כוכבים", "שקלו", "זוזי", "מינייהו", "והדר", "כיילן", "להו", "ואי", "לא", "נקיטו", "בהדייהו", "זוזי", "אוזיפונהו", "והדר", "שקילו", "מינייהו", "כי", "היכי", "דתיהוי", "הלואה", "גבייהו", "דאי", "לא", "עבדיתו", "הכי", "כי", "קא", "הוי", "יין", "נסך", "ברשותייכו", "קא", "הוי", "וכי", "שקילתו", "דמי", "יין", "נסך", "קא", "שקילתו", "ואי", "ס\"ד", "משיכה", "בעובד", "כוכבים", "קונה"]

def words : List String := paragraph6 ++ paragraph7
abbrev buyerOwns (pulled paid pullingAcquires : Bool) : Bool := paid || (pulled && pullingAcquires)

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 1).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 2 = ["רב", "אשי"]) else
  if p = «rav» then decide ((words.drop 42).take 3 = ["מדאמר", "להו", "רב"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 3).take 4 = ["משיכה", "בעובד", "כוכבים", "קונה"]) ∧
    (buyerOwns true false true = true ∧ buyerOwns true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p a : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 52).take 6 = ["שקלו", "זוזי", "מינייהו", "והדר", "כיילן", "להו"]) ∧
    (buyerOwns p true a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.PullingByAGentileBuyer
