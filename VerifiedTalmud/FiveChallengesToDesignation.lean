import VerifiedTalmud.Catalog
/-! 48a:3. Match scarf, monument and hewn grave on this side to pouch and craftsman on the next. Concatenate the two paragraph sequences. Even without fixing the exact length of the first side, the five positions have the given order. For a pouch set aside permanently compare Abaye’s rule giving effect to designation and Rava’s requiring actual use in the comparison. Restrict to a genuinely designated object and no independent bar. -/
namespace Talmud.FiveChallengesToDesignation
open Catalog

def words : List String := ["(סימן", "כפ\"ה", "נפשי\"ה", "דחציב\"א", "נכיס\"א", "דאומנ\"א)"]
def context48ap18 : List String := ["אלא", "אביי", "מתרץ", "לטעמיה", "ורבא", "מתרץ", "לטעמיה", "אביי", "מתרץ", "לטעמיה", "דכ\"ע", "הזמנה", "מילתא", "היא", "ת\"ק", "סבר", "דחזי", "ליה", "תפיס", "דלא", "חזי", "ליה", "לא", "תפיס"]
def context48ap20 : List String := ["ורבא", "מתרץ", "לטעמיה", "לכ\"ע", "הזמנה", "לאו", "מילתא", "היא", "תנא", "קמא", "סבר", "כי", "בזו", "ליה", "אחולי", "מחיל", "זילותיה", "גבי", "יורשין"]
def context48ap4 : List String := ["מיתיבי", "כפה", "שהוא", "טמא", "מדרס", "ונתנתו", "לספר", "טהור", "מן", "המדרס", "אבל", "טמא", "(מגע", "מדרס)", "אימא", "נתנתו", "וכרכתו"]
def context48ap7 : List String := ["ת\"ש", "נפש", "שבנאו", "לשם", "חי", "מותר", "בהנאה", "הוסיף", "בו", "דימוס", "אחד", "לשם", "מת", "אסור", "בהנאה", "הכא", "במאי", "עסקינן", "דרמא", "ביה", "מת"]
def context48ap10 : List String := ["ת\"ש", "החוצב", "קבר", "לאביו", "והלך", "וקברו", "בקבר", "אחר", "הרי", "זה", "לא", "יקבר", "בו", "עולמית", "התם", "משום", "כבוד", "אביו"]
def context48bp3 : List String := ["ת\"ש", "כיס", "שעשאו", "להניח", "בו", "תפילין", "אסור", "להניח", "בו", "מעות", "הניח", "בו", "תפילין", "יניח", "בו", "מעות", "אימא", "עשאו", "והניח", "בו", "תפילין", "אסור", "להניח", "בו", "מעות", "כדרב", "חסדא"]
def context48bp4 : List String := ["ת\"ש", "אמר", "לאומן", "עשה", "לי", "תיק", "של", "ספר", "או", "נרתיק", "של", "תפילין", "עד", "שלא", "נשתמש", "בהן", "קודש", "מותר", "להשתמש", "בהן", "חול", "נשתמש", "בהן", "קודש", "אסור", "להשתמש", "בהן", "חול"]


def restricted (designated used enough : Bool) := used || (designated && enough)
def ordered (a b c d e : Nat) : Prop := a < b ∧ b < c ∧ c < d ∧ d < e

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context48ap18.drop 1).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context48ap20.drop 0).take 1 = ["ורבא"]) else
  false

theorem sequence (pagesize : Nat) :
    ((context48ap4.drop 1).take 4 = ["כפה", "שהוא", "טמא", "מדרס"] ∧
     (context48ap7.drop 1).take 4 = ["נפש", "שבנאו", "לשם", "חי"] ∧
     (context48ap10.drop 1).take 3 = ["החוצב", "קבר", "לאביו"] ∧
     (context48bp3.drop 1).take 5 = ["כיס", "שעשאו", "להניח", "בו", "תפילין"] ∧
     (context48bp4.drop 1).take 7 = ["אמר", "לאומן", "עשה", "לי", "תיק", "של", "ספר"] ∧
     (words.drop 0).take 6 = ["(סימן", "כפ\"ה", "נפשי\"ה", "דחציב\"א", "נכיס\"א", "דאומנ\"א)"]) ∧
    (10 ≤ pagesize → ordered 4 7 10 (pagesize+3) (pagesize+4)) := by
  refine ⟨by decide, ?_⟩
  unfold ordered
  omega

theorem pointOfDispute (d u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (context48bp3.drop 1).take 5 = ["כיס", "שעשאו", "להניח", "בו", "תפילין"] ∧
     (context48bp4.drop 1).take 7 = ["אמר", "לאומן", "עשה", "לי", "תיק", "של", "ספר"] ∧
     (words.drop 4).take 2 = ["נכיס\"א", "דאומנ\"א)"]) ∧
    (restricted d u true ≠ restricted d u false ↔ d = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases u <;> decide

end Talmud.FiveChallengesToDesignation
