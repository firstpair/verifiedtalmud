import VerifiedTalmud.Catalog
/-! 112b:1, 112b:2. For Rav Ashi’s answer to Rav Yeimar, label each person by the tribes of father and mother in that order. Swapping them preserves the required pairing only if both tribes coincide. Among the two proposed routes in this baraita, give each a separate verse. Assigning the later one to a husband leaves the first for transfer through a son. -/
namespace Talmud.TribalOriginOnEachSide
open Catalog

def paragraph1 : List String := ["אי", "הכי", "האי", "לאחד", "ממשפחת", "מטה", "אביה", "ואמה", "מיבעי", "ליה", "אי", "כתיב", "הכי", "הוה", "אמינא", "אפילו", "איפכא", "קא", "משמע", "לן"]
def paragraph2 : List String := ["תניא", "בסבת", "הבן", "ותניא", "בסבת", "הבעל", "תניא", "בסבת", "הבן", "(במדבר", "לו,", "ז)", "ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה", "בסבת", "הבן", "הכתוב", "מדבר"]
def context112ap12 : List String := ["א\"ל", "רב", "יימר", "לרב", "אשי", "אי", "אמרת", "בשלמא", "שכבר", "הוסבה", "היינו", "דמתוקמא", "קרא", "בין", "בסבת", "הבן", "בין", "בסבת", "הבעל"]
def context112ap13 : List String := ["אלא", "אי", "אמרת", "לא", "אמרינן", "שכבר", "הוסבה", "כי", "מינסבא", "לאחד", "ממשפחת", "מטה", "אביה", "מאי", "הוה", "הא", "מתעקרא", "נחלה", "משבטא", "דאימא", "לשבטא", "דאבא"]
def context112ap14 : List String := ["דמנסבינן", "לה", "לגברא", "דאבוהי", "משבטא", "דאבוה", "ואימיה", "משבטא", "דאימה"]
def context112bp3 : List String := ["אתה", "אומר", "בסבת", "הבן", "או", "אינו", "אלא", "בסבת", "הבעל", "כשהוא", "אומר", "(במדבר", "לו,", "ט)", "ולא", "תסוב", "נחלה", "ממטה", "למטה", "אחר", "הרי", "בסבת", "הבעל", "אמור", "הא", "מה", "אני", "מקיים", "ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה", "בסבת", "הבן", "הכתוב", "מדבר"]
def words : List String := paragraph1 ++ paragraph2

def paired (p m a b : Nat) := p = a ∧ m = b
def remaining (son husband : Bool) := son && !husband

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context112ap12.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rav-yeimar» then decide ((context112ap12.drop 1).take 2 = ["רב", "יימר"]) else
  false

theorem ordered (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yeimar» = true ∧
     (context112ap13.drop 15).take 7 = ["הא", "מתעקרא", "נחלה", "משבטא", "דאימא", "לשבטא", "דאבא"] ∧
     (context112ap14.drop 3).take 6 = ["דאבוהי", "משבטא", "דאבוה", "ואימיה", "משבטא", "דאימה"] ∧
     (words.drop 3).take 7 = ["לאחד", "ממשפחת", "מטה", "אביה", "ואמה", "מיבעי", "ליה"] ∧
     (words.drop 13).take 4 = ["הוה", "אמינא", "אפילו", "איפכא"]) ∧
    (paired a b a b ∧ (paired a b b a ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  unfold paired
  omega

theorem twoVerses (son husband : Bool) :
    ((context112bp3.drop 20).take 4 = ["הרי", "בסבת", "הבעל", "אמור"] ∧
     (words.drop 32).take 12 = ["ולא", "תסוב", "נחלה", "לבני", "ישראל", "ממטה", "אל", "מטה", "בסבת", "הבן", "הכתוב", "מדבר"]) ∧
    ((remaining son husband = true ↔ son = true ∧ husband = false)) := by
  refine ⟨by decide, ?_⟩
  cases son <;> cases husband <;> decide

end Talmud.TribalOriginOnEachSide
