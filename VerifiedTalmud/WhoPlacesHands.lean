import VerifiedTalmud.Catalog
/-! 93a:14–16. The flags say the person has understanding, is of Israel, and can see. The first three lack understanding, and the gentile is excluded by “the children of Israel”. Rav Ḥisda and Rav Yitzḥak bar Avdimi derive it by verbal analogy, one from the elders of the congregation and one from the burnt offering of appearance; the passage does not say which holds which. -/
namespace Talmud.WhoPlacesHands
open Catalog

def paragraph14 : List String := ["גמ׳", "בשלמא", "חרש", "שוטה", "וקטן", "דלאו", "בני", "דעה", "נינהו", "עובד", "כוכבים", "נמי", "(ויקרא", "א,", "ב)", "בני", "ישראל", "סומכין", "ואין", "עובדי", "כוכבים", "סומכין", "אלא", "סומא", "מאי", "טעמא", "לא"]
def paragraph15 : List String := ["רב", "חסדא", "ורב", "יצחק", "בר", "אבדימי", "חד", "אמר", "אתיא", "סמיכה", "סמיכה", "מזקני", "עדה"]
def paragraph16 : List String := ["וחד", "אמר", "אתיא", "סמיכה", "סמיכה", "מעולת", "ראייה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev placesHands (understanding israelite sighted : Bool) : Bool := understanding && israelite && sighted

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 27).take 4 = ["רב", "חסדא", "ורב", "יצחק"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 29).take 4 = ["ורב", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 15).take 7 = ["בני", "ישראל", "סומכין", "ואין", "עובדי", "כוכבים", "סומכין"]) ∧
    (placesHands true true true = true ∧ placesHands false true true = false ∧ placesHands true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 35).take 5 = ["אתיא", "סמיכה", "סמיכה", "מזקני", "עדה"] ∧
     (words.drop 42).take 5 = ["אתיא", "סמיכה", "סמיכה", "מעולת", "ראייה"]) ∧
    (placesHands true true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoPlacesHands
