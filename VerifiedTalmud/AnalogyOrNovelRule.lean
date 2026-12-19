import VerifiedTalmud.Catalog
/-! 7a:4–7, 7a:8–10, 7a:11–12, 7a:13, 7a:14–15. Return from Rav Shimi bar Ashi’s argument to the original proposal about a positive command. In either version of the severity objection the explicit kindling prohibition blocks the proposed permission. Within the comparison about eating sacred meat while impure, the particular case confines the inference to altar offerings and leaves maintenance property outside. Mark prohibition true. The peace-offering example agrees in direction with its class, whereas the levirate exception reverses direction. For the exceptional case require an express return to the general rule. The special thumb and toe rite prompts the question. In the continuation the comparison to a sin offering expressly restores the altar blood and portions. -/
namespace Talmud.AnalogyOrNovelRule
open Catalog

def paragraph4 : List String := ["ולמאי", "דסליק", "אדעתיה", "מעיקרא", "דאתי", "עשה", "ודחי", "ל\"ת", "מאי", "או", "אינו", "דקאמר"]
def paragraph5 : List String := ["ה\"ק", "מה", "אני", "מקיים", "(שמות", "לא,", "יד)", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממיתת", "ב\"ד", "אבל", "מיתת", "ב\"ד", "דחי", "שבת", "דאתי", "עשה", "ודחי", "ל\"ת"]
def paragraph6 : List String := ["הדר", "אמר", "אימר", "דאמרינן", "דאתי", "עשה", "ודחי", "לא", "תעשה", "לא", "תעשה", "גרידא", "ל\"ת", "שיש", "בו", "כרת", "מי", "שמעת", "ליה", "דדחי", "הדר", "אמר", "אטו", "עשה", "דוחה", "את", "ל\"ת", "לאו", "לא", "תעשה", "חמור", "מיניה", "וקאתי", "עשה", "ודחי", "ליה"]
def paragraph7 : List String := ["מה", "לי", "חומרא", "זוטא", "ומה", "לי", "חומרא", "רבה", "ת\"ל", "לא", "תבערו"]
def paragraph8 : List String := ["אלא", "[איצטריך]", "סד\"א", "תיהוי", "האי", "אשת", "אח", "דבר", "שהיה", "בכלל", "ויצא", "מן", "הכלל", "ללמד", "לא", "ללמד", "על", "עצמו", "יצא", "אלא", "ללמד", "על", "הכלל", "כולו", "יצא"]
def paragraph9 : List String := ["דתניא", "דבר", "שהיה", "בכלל", "ויצא", "מן", "הכלל", "וכו'", "כיצד"]
def paragraph10 : List String := ["(ויקרא", "ז,", "כ)", "והנפש", "אשר", "תאכל", "בשר", "מזבח", "השלמים", "וטומאתו", "עליו", "והלא", "שלמים", "בכלל", "קדשים", "היו", "ולמה", "יצאו", "להקיש", "אליהן", "ולומר", "לך", "מה", "שלמים", "מיוחדים", "קדשי", "מזבח", "אף", "כל", "קדשי", "מזבח", "יצאו", "קדשי", "בדק", "הבית"]
def paragraph11 : List String := ["הכא", "נמי", "הא", "אשת", "אח", "בכלל", "כל", "העריות", "היתה", "ולמה", "יצתה", "להקיש", "אליה", "ולומר", "לך", "מה", "אשת", "אח", "שריא", "אף", "כל", "עריות", "נמי", "שריין"]
def paragraph12 : List String := ["מי", "דמי", "התם", "כלל", "באיסור", "ופרט", "באיסור", "הכא", "כלל", "באיסור", "ופרט", "בהיתר"]
def paragraph13 : List String := ["הא", "לא", "דמי", "אלא", "לדבר", "שהיה", "בכלל", "ויצא", "לידון", "בדבר", "החדש", "שאי", "אתה", "יכול", "להחזירו", "לכללו", "עד", "שיחזירנו", "לך", "הכתוב", "בפירוש", "דתניא", "דבר", "שהיה", "בכלל", "ויצא", "לידון", "בדבר", "החדש", "אי", "אתה", "רשאי", "להחזירו", "לכללו", "עד", "שיחזירנו", "לך", "הכתוב", "בפירוש"]
def paragraph14 : List String := ["כיצד", "(ויקרא", "יד,", "יג)", "ושחט", "את", "הכבש", "במקום", "אשר", "ישחט", "את", "החטאת", "ואת", "העולה", "במקום", "הקדש", "כי", "כחטאת", "האשם", "הוא", "לכהן", "שאין", "ת\"ל", "כחטאת", "האשם", "ומה", "ת\"ל", "כחטאת", "האשם"]
def paragraph15 : List String := ["לפי", "שיצא", "אשם", "מצורע", "לידון", "בדבר", "החדש", "בבהן", "יד", "ובהן", "רגל", "הימנית", "יכול", "לא", "יהא", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context6bp16 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "האי", "תנא", "לא", "משום", "דאתי", "עשה", "ודחי", "ל\"ת", "אלא", "משום", "דמייתי", "מק\"ו", "וה\"ק", "מה", "אני", "מקיים", "מחלליה", "מות", "יומת", "בשאר", "מלאכות", "חוץ", "ממיתת", "ב\"ד", "אבל", "מיתת", "ב\"ד", "דחיא", "שבת", "מק\"ו"]
def context7bp1 : List String := ["תלמוד", "לומר", "(ויקרא", "יד,", "יג)", "כי", "כחטאת", "האשם", "הוא", "מה", "חטאת", "טעונה", "מתן", "דמים", "ואימורים", "לגבי", "מזבח", "אף", "אשם", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]
def permits (inferred blocked : Bool) := inferred && !blocked
def comparable (general specific : Bool) := general == specific
def restore (special express : Bool) := !special || express
def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((context6bp16.drop 0).take 5 = ["אמר", "רב", "שימי", "בר", "אשי"]) else
  false

theorem kindling (inference : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 0).take 4 = ["ולמאי", "דסליק", "אדעתיה", "מעיקרא"] ∧
     (words.drop 24).take 3 = ["חוץ", "ממיתת", "ב\"ד"] ∧
     (words.drop 48).take 4 = ["ל\"ת", "שיש", "בו", "כרת"] ∧
     (words.drop 80).take 3 = ["ת\"ל", "לא", "תבערו"]) ∧
    (permits inference true = false) := by
  refine ⟨by decide, ?_⟩
  cases inference <;> decide

theorem altar (altar : Bool) :
    ((words.drop 83).take 2 = ["אלא", "[איצטריך]"] ∧
     (words.drop 97).take 5 = ["לא", "ללמד", "על", "עצמו", "יצא"] ∧
     (words.drop 108).take 4 = ["דתניא", "דבר", "שהיה", "בכלל"] ∧
     (words.drop 139).take 5 = ["מה", "שלמים", "מיוחדים", "קדשי", "מזבח"] ∧
     (words.drop 148).take 4 = ["יצאו", "קדשי", "בדק", "הבית"]) ∧
    (permits true (!altar) = altar) := by
  refine ⟨by decide, ?_⟩
  cases altar <;> decide

theorem opposite  :
    ((words.drop 167).take 9 = ["מה", "אשת", "אח", "שריא", "אף", "כל", "עריות", "נמי", "שריין"] ∧
     (words.drop 178).take 5 = ["התם", "כלל", "באיסור", "ופרט", "באיסור"] ∧
     (words.drop 183).take 5 = ["הכא", "כלל", "באיסור", "ופרט", "בהיתר"]) ∧
    (comparable true true = true ∧ comparable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem newRule (explicitText : Bool) :
    ((words.drop 195).take 4 = ["ויצא", "לידון", "בדבר", "החדש"] ∧
     (words.drop 204).take 5 = ["עד", "שיחזירנו", "לך", "הכתוב", "בפירוש"]) ∧
    (restore true explicitText = explicitText) := by
  refine ⟨by decide, ?_⟩
  cases explicitText <;> decide

theorem guilt  :
    ((words.drop 243).take 5 = ["כי", "כחטאת", "האשם", "הוא", "לכהן"] ∧
     (words.drop 256).take 4 = ["לפי", "שיצא", "אשם", "מצורע"] ∧
     (words.drop 268).take 9 = ["יכול", "לא", "יהא", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]) ∧
    (((context7bp1.drop 17).take 8 = ["אף", "אשם", "טעון", "מתן", "דמים", "ואימורים", "לגבי", "מזבח"]) ∧ (restore true false = false ∧ restore true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnalogyOrNovelRule
