import VerifiedTalmud.Catalog
/-! 22a:17–18. The flags record that payment is demanded and that the man has the money. The saying is attributed to Rabbi Yoḥanan or to Rabbi Elazar. Let m and e be the hours of morning and evening on one day. -/
namespace Talmud.LossOfFirstWife
open Catalog

def paragraph17 : List String := ["א\"ר", "יוחנן", "ואיתימא", "ר'", "אלעזר", "אין", "אשתו", "של", "אדם", "מתה", "אלא", "אם", "כן", "מבקשין", "ממנו", "ממון", "ואין", "לו", "שנאמר", "(משלי", "כב,", "כז)", "ואם", "אין", "לך", "לשלם", "למה", "יקח", "משכבך", "מתחתיך"]
def paragraph18 : List String := ["וא\"ר", "יוחנן", "כל", "אדם", "שמתה", "אשתו", "ראשונה", "כאילו", "חרב", "בהמ\"ק", "בימיו", "שנאמר", "(יחזקאל", "כד,", "טז)", "בן", "אדם", "הנני", "לוקח", "ממך", "את", "מחמד", "עיניך", "במגפה", "לא", "תספד", "ולא", "תבכה", "ולא", "תבוא", "דמעתך", "וכתיב", "(יחזקאל", "כד,", "יח)", "ואדבר", "אל", "העם", "בבקר", "ותמת", "אשתי", "בערב", "וכתיב", "(יחזקאל", "כד,", "כא)", "הנני", "מחלל", "את", "מקדשי", "גאון", "עוזכם", "מחמד", "עיניכם"]

def words : List String := paragraph17 ++ paragraph18
abbrev taken (demanded hasMoney : Bool) := demanded && !hasMoney

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["מבקשין", "ממנו", "ממון", "ואין", "לו"]) ∧
    (taken d m = true ↔ d = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (m e : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 7 = ["ואדבר", "אל", "העם", "בבקר", "ותמת", "אשתי", "בערב"]) ∧
    (m < e → m ≠ e ∧ ¬ e ≤ m) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LossOfFirstWife
