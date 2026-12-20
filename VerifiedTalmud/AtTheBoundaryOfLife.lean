import VerifiedTalmud.Catalog
/-! 38b:3, 38b:5–6, 38b:11. In Rava’s argument let the first test exclude prior maternal death and the second require survival past completion. The extra condition then does work exactly at simultaneous separation. Times are ordered natural numbers. Among the two types of limb movement described, the exceptional failure is confined to a small animal’s foreleg. The bird’s wing or tail is the baraita’s separate addition and lies outside these limb coordinates. Suppose someone other than the actor expressly supplied the intention. The opening view attributes it inside alone. Rabbi Eliezer transfers that attribution outside and Rabbi Yosei rejects it even inside. Thus the intermediate position agrees with a different extreme in each setting. -/
namespace Talmud.AtTheBoundaryOfLife
open Catalog

def paragraph3 : List String := ["אלא", "פשיטא", "זה", "פירש", "למיתה", "וזה", "פירש", "לחיים", "אי", "אמרת", "בשלמא", "בעינן", "חיותא", "בסוף", "לידה", "היינו", "דאיצטריך", "קרא", "למעוטי", "אלא", "אי", "אמרת", "לא", "בעינן", "חיותא", "בסוף", "לידה", "למה", "ליה", "מכי", "יולד", "נפקא"]
def paragraph5 : List String := ["במה", "דברים", "אמורים", "ביד", "אבל", "ברגל", "בין", "פשטה", "ולא", "כפפה", "בין", "כפפה", "ולא", "פשטה", "כשרה", "בד\"א", "בדקה", "אבל", "בגסה", "בין", "ביד", "בין", "ברגל", "בין", "פשטה", "ולא", "כפפה", "בין", "כפפה", "ולא", "פשטה", "כשרה", "ועוף", "אפילו", "לא", "רפרף", "אלא", "גפו", "ולא", "כשכש", "אלא", "זנבו", "הרי", "זה", "פירכוס"]
def paragraph6 : List String := ["מאי", "קמ\"ל", "כולהו", "תננהי", "בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה", "שאינה", "אלא", "הוצאת", "נפש", "יד", "אין", "רגל", "לא", "דקה", "אין", "גסה", "לא", "עוף", "איצטריכא", "ליה", "דלא", "תנן:"]
def paragraph11 : List String := ["איכא", "דאמרי", "בדשמעיניה", "דחשיב", "פליגי", "ת\"ק", "סבר", "כי", "אמרינן", "זה", "מחשב", "וזה", "עובד", "הני", "מילי", "בפנים", "אבל", "בחוץ", "לא", "חוץ", "מפנים"]
def context38bp4 : List String := ["אמר", "רבא", "הלכתא", "כי", "הא", "מתניתא", "בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה"]
def context39ap1 : List String := ["לא", "ילפינן", "ואתא", "רבי", "אליעזר", "למימר", "ילפינן", "חוץ", "מפנים", "ואתא", "רבי", "יוסי", "למימר", "אפילו", "בפנים", "נמי", "זה", "מחשב", "וזה", "עובד", "לא", "אמרינן"]
def context38bp1 : List String := ["(ויקרא", "כב,", "כז)", "או", "כשב", "פרט", "לכלאים", "או", "עז", "פרט", "לנדמה", "כי", "יולד", "פרט", "ליוצא", "דופן", "שבעת", "ימים", "פרט", "למחוסר", "זמן", "תחת", "אמו", "פרט", "ליתום"]
def context38bp10 : List String := ["מיהו", "ת\"ק", "סבר", "אי", "שמעיניה", "דחשיב", "אין", "אי", "לא", "לא", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים", "לא", "אמרינן", "ור\"א", "סבר", "אע\"ג", "דלא", "שמעיניה", "דחשיב", "סתם", "מחשבת", "עובד", "כוכבים", "לעבודת", "כוכבים", "אמרינן", "ואתא", "רבי", "יוסי", "למימר", "אע\"ג", "דשמעיניה", "דחשיב", "זה", "מחשב", "וזה", "עובד", "לא", "אמרינן"]
def words : List String := paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph11

def qualifies (small front onlyExtension : Bool) := !(small && front && onlyExtension)
def attributed (inside transfer accepts : Bool) := accepts && (inside || transfer)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context38bp4.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context39ap1.drop 3).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context39ap1.drop 10).take 2 = ["רבי", "יוסי"]) else
  false

theorem simultaneous (birth death : Nat) :
    (inPassage «rava» = true ∧
     (context38bp1.drop 11).take 5 = ["כי", "יולד", "פרט", "ליוצא", "דופן"] ∧
     (context38bp1.drop 21).take 4 = ["תחת", "אמו", "פרט", "ליתום"] ∧
     (words.drop 2).take 6 = ["זה", "פירש", "למיתה", "וזה", "פירש", "לחיים"]) ∧
    ((birth ≤ death ∧ ¬ birth < death) ↔ birth = death) := by
  refine ⟨by decide, ?_⟩
  omega

theorem newCase (small front : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 11 = ["אבל", "ברגל", "בין", "פשטה", "ולא", "כפפה", "בין", "כפפה", "ולא", "פשטה", "כשרה"] ∧
     (words.drop 100).take 5 = ["עוף", "איצטריכא", "ליה", "דלא", "תנן:"]) ∧
    ((qualifies small front true ≠ qualifies small front false ↔ small = true ∧ front = true) ∧ qualifies false front true = true) := by
  refine ⟨by decide, ?_⟩
  cases small <;> cases front <;> decide

theorem disputedTransfer (inside : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (context38bp10.drop 3).take 7 = ["אי", "שמעיניה", "דחשיב", "אין", "אי", "לא", "לא"] ∧
     (words.drop 107).take 3 = ["בדשמעיניה", "דחשיב", "פליגי"] ∧
     (words.drop 124).take 2 = ["חוץ", "מפנים"]) ∧
    ((attributed inside false true = attributed inside true true ↔ inside = true) ∧ (attributed inside false true = attributed inside false false ↔ inside = false)) := by
  refine ⟨by decide, ?_⟩
  cases inside <;> decide

end Talmud.AtTheBoundaryOfLife
