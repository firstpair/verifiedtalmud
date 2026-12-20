import VerifiedTalmud.Catalog
/-! 3b:9. An alternative to Rava’s military example concerns a prepared feast and the death of the parent responsible. Applying the later sale qualification, the loss of that organizer matters when the preparations cannot be recovered. Index the wedding day by zero. The feast precedes the formal mourning period. Together the two disjoint intervals cover exactly the first fourteen days, without deciding separate private restrictions. -/
namespace Talmud.AnUrgentWeddingAndTwoWeeks
open Catalog

def words : List String := ["ואיבעית", "אימא", "מאי", "מחמת", "האונס", "כדתני'", "הרי", "שהיה", "פתו", "אפוי", "וטבחו", "טבוח", "ויינו", "מזוג", "ומת", "אביו", "של", "חתן", "או", "אמה", "של", "כלה", "מכניסין", "את", "המת", "לחדר", "ואת", "החתן", "ואת", "הכלה", "לחופה"]
def context3bp8 : List String := ["אמר", "רבא", "דאמרי", "שר", "צבא", "בא", "לעיר", "ה\"ד", "אי", "דאתי", "וחליף", "ליעכב", "לא", "צריכא", "דאתי", "וקבע", "בג'", "מיהא", "לכנוס", "אספרווא", "דידיה", "בג'", "קאתו"]
def context3bp7 : List String := ["ובשני", "לא", "יכנוס", "ואם", "מחמת", "האונס", "מותר", "מאי", "אונס", "אילימא", "הא", "דאמרן", "התם", "קרי", "ליה", "סכנה", "והכא", "קא", "קרי", "ליה", "אונס", "ותו", "התם", "נהגו", "הכא", "מותר"]
def context4ap1 : List String := ["ובועל", "בעילת", "מצוה", "ופורש", "ונוהג", "שבעת", "ימי", "המשתה", "ואחר", "כך", "נוהג", "שבעת", "ימי", "אבילות", "וכל", "אותן", "הימים", "הוא", "ישן", "בין", "האנשים", "והיא", "ישנה", "בין", "הנשים", "ואין", "מונעין", "תכשיטין", "מן", "הכלה", "כל", "שלשים", "יום"]
def context4ap2 : List String := ["ודוקא", "אביו", "של", "חתן", "או", "אמה", "של", "כלה", "דליכא", "איניש", "דטרח", "להו", "אבל", "איפכא", "לא"]
def context4ap3 : List String := ["אמר", "רפרם", "בר", "פפא", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "שנתן", "מים", "על", "גבי", "בשר", "אבל", "לא", "נתן", "מים", "על", "גבי", "בשר", "מזדבן"]


def urgent (prepared organizerLost canSell : Bool) :=
  prepared && organizerLost && !canSell
def feast (n : Nat) := n < 7
def mourning (n : Nat) := 7 ≤ n ∧ n < 14

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context3bp8.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem alternative (p s : Bool) :
    (inPassage «rava» = true ∧
     (context3bp7.drop 0).take 7 = ["ובשני", "לא", "יכנוס", "ואם", "מחמת", "האונס", "מותר"] ∧
     (context4ap2.drop 8).take 7 = ["דליכא", "איניש", "דטרח", "להו", "אבל", "איפכא", "לא"] ∧
     (context4ap3.drop 15).take 8 = ["אבל", "לא", "נתן", "מים", "על", "גבי", "בשר", "מזדבן"] ∧
     (words.drop 0).take 5 = ["ואיבעית", "אימא", "מאי", "מחמת", "האונס"] ∧
     (words.drop 8).take 6 = ["פתו", "אפוי", "וטבחו", "טבוח", "ויינו", "מזוג"] ∧
     (words.drop 14).take 8 = ["ומת", "אביו", "של", "חתן", "או", "אמה", "של", "כלה"]) ∧
    (urgent p true s ≠ urgent p false s ↔ p = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem order (n : Nat) :
    ((context4ap1.drop 4).take 10 = ["ונוהג", "שבעת", "ימי", "המשתה", "ואחר", "כך", "נוהג", "שבעת", "ימי", "אבילות"] ∧
     (words.drop 22).take 9 = ["מכניסין", "את", "המת", "לחדר", "ואת", "החתן", "ואת", "הכלה", "לחופה"]) ∧
    (((feast n ∨ mourning n) ↔ n < 14) ∧ ¬ (feast n ∧ mourning n)) := by
  refine ⟨by decide, ?_⟩
  unfold feast mourning
  omega

end Talmud.AnUrgentWeddingAndTwoWeeks
