import VerifiedTalmud.Catalog
import VerifiedTalmud.OwnerAndOfferingInFourServices
/-! 13a:3, 13a:5–6, 13a:7, 13a:18–19, 13a:20–21. In the first explanation of ben Azzai, require the possibility of both communal and individual offerings. This excludes the individual-only case even when the proposed basic comparison holds. Within the mishna’s paschal and sin offerings, require correct designation throughout the act. A mixed pair fails in both orders. Limit to the mishna’s list at this stage. The conveyance exception changes one entry only. The later distinction of necessary conveyance is separate. Compare restricting the operative act to application with including the necessary acts leading to eating. For receipt put application false and necessary service true. Test necessity for atonement as a second condition. This is the baraita’s filter for the act during which the thought occurs. -/
namespace Talmud.FourActsAndEssentialService
open Catalog

def paragraph3 : List String := ["אשם", "פריך", "מה", "להצד", "השוה", "שבהן", "שכן", "ישנן", "בצבור", "כביחיד"]
def paragraph5 : List String := ["מתני׳", "הפסח", "והחטאת", "ששחטן", "שלא", "לשמן", "קבל", "והלך", "וזרק", "שלא", "לשמן", "או", "לשמן", "ושלא", "לשמן", "או", "שלא", "לשמן", "ולשמן", "פסולים"]
def paragraph6 : List String := ["כיצד", "לשמן", "ושלא", "לשמן", "לשם", "פסח", "ולשם", "שלמים", "שלא", "לשמן", "ולשמן", "לשם", "שלמים", "ולשם", "פסח"]
def paragraph7 : List String := ["שהזבח", "נפסל", "בארבעה", "דברים", "בשחיטה", "ובקבול", "ובהילוך", "ובזריקה"]
def paragraph18 : List String := ["ומחשבת", "פיגול", "לא", "פסלה", "בקבלה"]
def paragraph19 : List String := ["והתניא", "יכול", "לא", "תהא", "מחשבה", "מועלת", "אלא", "בזריקה", "בלבד", "מנין", "לרבות", "שחיטה", "וקבלה", "ת\"ל", "(ויקרא", "ז,", "יח)", "ואם", "האכל", "יאכל", "מבשר", "זבח", "שלמיו", "(פיגול", "הוא)", "לא", "ירצה", "בדברים", "המביאין", "לידי", "אכילה", "הכתוב", "מדבר"]
def paragraph20 : List String := ["יכול", "שאני", "מרבה", "אף", "שפיכת", "שיריים", "והקטרת", "אימורין"]
def paragraph21 : List String := ["ת\"ל", "(ויקרא", "ז,", "יח)", "ביום", "השלישי", "לא", "ירצה", "המקריב", "אותו", "לא", "יחשב", "זריקה", "בכלל", "היתה", "ולמה", "יצתה", "להקיש", "אליה", "לומר", "לך", "מה", "זריקה", "מיוחדת", "שהיא", "עבודה", "(ומכפרת)", "ומעכבת", "כפרה", "אף", "כל", "עבודה", "ומעכבת", "כפרה", "יצאו", "שפיכת", "שיריים", "והקטרת", "אימורין", "שאין", "מעכבין", "את", "הכפרה"]
def context13ap4 : List String := ["ואיבעית", "אימא", "צד", "כרת", "נמי", "פריך", "ובן", "עזאי", "גמרא", "גמיר", "לה", "והא", "דקאמר", "רב", "הונא", "קל", "וחומר", "לא", "אמרה", "אלא", "לחדד", "בה", "תלמידיו:"]
def context13ap8 : List String := ["רבי", "שמעון", "מכשיר", "בהילוך", "שהיה", "אומר", "אי", "אפשר", "שלא", "בשחיטה", "ושלא", "בקבלה", "ושלא", "בזריקה", "אבל", "אפשר", "בלא", "הילוך", "שוחט", "בצד", "המזבח", "וזורק"]
def context13ap2 : List String := ["אשם", "נמי", "לייתי"]
def words : List String := paragraph3 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21

open OwnerAndOfferingInFourServices
def validIntent (first second : Bool) := first && second
def reaches (allFour : Bool) (act : Act) := allFour || decide (act ≠ .convey)
def relevant (rite necessary : Bool) := rite && necessary

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((context13ap4.drop 6).take 2 = ["ובן", "עזאי"]) else
  if p = «shimon-bar-yochai» then decide ((context13ap8.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem individualOnly (similar communal : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (context13ap2.drop 0).take 3 = ["אשם", "נמי", "לייתי"] ∧
     (words.drop 0).take 2 = ["אשם", "פריך"] ∧
     (words.drop 6).take 4 = ["שכן", "ישנן", "בצבור", "כביחיד"]) ∧
    ((similar && communal) ≠ similar ↔ similar = true ∧ communal = false) := by
  refine ⟨by decide, ?_⟩
  cases similar <;> cases communal <;> decide

theorem orderOfIntents (x y : Bool) :
    ((words.drop 21).take 8 = ["או", "לשמן", "ושלא", "לשמן", "או", "שלא", "לשמן", "ולשמן"] ∧
     (words.drop 34).take 4 = ["לשם", "פסח", "ולשם", "שלמים"] ∧
     (words.drop 41).take 4 = ["לשם", "שלמים", "ולשם", "פסח"]) ∧
    (validIntent x y = validIntent y x ∧ (x ≠ y → validIntent x y = false)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

theorem exceptionToTheFour (a : Act) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context13ap8.drop 2).take 2 = ["מכשיר", "בהילוך"] ∧
     (words.drop 49).take 4 = ["בשחיטה", "ובקבול", "ובהילוך", "ובזריקה"]) ∧
    (reaches true a ≠ reaches false a ↔ a = .convey) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem receiptOfBlood (application requiredAct : Bool) :
    ((words.drop 53).take 5 = ["ומחשבת", "פיגול", "לא", "פסלה", "בקבלה"] ∧
     (words.drop 67).take 4 = ["מנין", "לרבות", "שחיטה", "וקבלה"]) ∧
    ((application || requiredAct) ≠ application ↔ application = false ∧ requiredAct = true) := by
  refine ⟨by decide, ?_⟩
  cases application <;> cases requiredAct <;> decide

theorem omissibleActs (r n : Bool) :
    ((words.drop 94).take 5 = ["אף", "שפיכת", "שיריים", "והקטרת", "אימורין"] ∧
     (words.drop 138).take 4 = ["שאין", "מעכבין", "את", "הכפרה"]) ∧
    (relevant r n ≠ r ↔ r = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases n <;> decide

end Talmud.FourActsAndEssentialService
