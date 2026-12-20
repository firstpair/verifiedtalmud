import VerifiedTalmud.Catalog
/-! 4b:1, 4b:18. The opening proposal contrasts Rabba’s concern for knowledge with Rava’s concern for witnesses. It isolates a learned source with no local corroboration. Their later replies show why this need not assign the dispute to the earlier authorities. Assume a valid delivery and model only the two stated routes. If speech fails, verification of the signatures becomes decisive. The next question tests whether the agent was eligible in the first place. -/
namespace Talmud.LearnedCourtsAndUnavailableWitnesses
open Catalog

def paragraph1 : List String := ["והני", "גמירי", "ומר", "סבר", "לפי", "שאין", "עדים", "מצויין", "לקיימו", "והני", "נמי", "לא", "שכיחי"]
def paragraph18 : List String := ["תנן", "המביא", "גט", "ממדינת", "הים", "ואינו", "יכול", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "אם", "יש", "עליו", "עדים", "יתקיים", "בחותמיו", "והוינן", "בה", "מאי", "ואינו", "יכול", "לומר"]
def context4bp2 : List String := ["רבה", "מתרץ", "לטעמיה", "ורבא", "מתרץ", "לטעמיה", "רבה", "מתרץ", "לטעמיה", "דכולי", "עלמא", "לפי", "שאין", "בקיאין", "לשמה", "והכא", "בגזירת", "מוליך", "אטו", "מביא", "קמיפלגי"]
def context4bp5 : List String := ["ורבא", "מתרץ", "לטעמיה", "דכולי", "עלמא", "לפי", "שאין", "עדים", "מצויין", "לקיימו", "ורבנן", "בתראי", "לפרושי", "טעמיה", "דתנא", "קמא", "הוא", "דאתו"]
def context4ap13 : List String := ["תנן", "וחכמים", "אומרים", "אינו", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם", "אלא", "המביא", "ממדינת", "הים", "והמוליך", "מכלל", "דתנא", "קמא", "סבר", "מוליך", "לא", "צריך", "מאי", "לאו", "בהא", "קמיפלגי", "דמר", "סבר", "לפי", "שאין", "בקיאין", "לשמה"]
def context5ap1 : List String := ["אילימא", "חרש", "חרש", "בר", "איתויי", "גיטא", "הוא", "והתנן", "הכל", "כשרים", "להביא", "את", "הגט", "חוץ", "מחרש", "שוטה", "וקטן"]
def context5ap2 : List String := ["ואמר", "רב", "יוסף", "הכא", "במאי", "עסקינן", "כגון", "שנתנו", "לה", "כשהוא", "פקח", "ולא", "הספיק", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "עד", "שנתחרש", "לרבא", "ניחא", "לרבה", "קשיא"]
def words : List String := paragraph1 ++ paragraph18

def concerns (informed witnesses : Bool) := (!informed,!witnesses)
def fallback (declaration attested : Bool) := declaration || attested

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context4bp2.drop 0).take 3 = ["רבה", "מתרץ", "לטעמיה"]) else
  if p = «rava» then decide ((context4bp5.drop 0).take 3 = ["ורבא", "מתרץ", "לטעמיה"]) else
  false

theorem outbound (k w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (context4ap13.drop 11).take 4 = ["המביא", "ממדינת", "הים", "והמוליך"] ∧
     (words.drop 0).take 2 = ["והני", "גמירי"] ∧
     (words.drop 4).take 9 = ["לפי", "שאין", "עדים", "מצויין", "לקיימו", "והני", "נמי", "לא", "שכיחי"]) ∧
    (concerns k w = (false,true) ↔ k = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases w <;> decide

theorem substitute (attested d : Bool) :
    ((context5ap1.drop 2).take 5 = ["חרש", "בר", "איתויי", "גיטא", "הוא"] ∧
     (context5ap2.drop 11).take 3 = ["ולא", "הספיק", "לומר"] ∧
     (words.drop 18).take 7 = ["ואינו", "יכול", "לומר", "בפני", "נכתב", "ובפני", "נחתם"] ∧
     (words.drop 25).take 6 = ["אם", "יש", "עליו", "עדים", "יתקיים", "בחותמיו"]) ∧
    (fallback false attested = attested ∧ (fallback d true ≠ fallback d false ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases attested <;> cases d <;> decide

end Talmud.LearnedCourtsAndUnavailableWitnesses
