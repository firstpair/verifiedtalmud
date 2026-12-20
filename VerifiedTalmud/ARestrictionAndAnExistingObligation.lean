import VerifiedTalmud.Catalog
/-! 70a:10, 70a:11–12, 70a:13. Use Rabbi Yosei’s distinction between lack of a limit and a thirty-day duration. For a fixed term the poorer case does not meet the first condition. The wealthier case reaches the threshold on day thirty. Apply the same test in either direction. A vow alone cannot displace an existing obligation. Consequently two otherwise similar vows can differ in effect only with a difference in the underlying obligations. The first proposal would treat the power as exercised. The next side retracts that inference and requires an actual instruction. The later question of which needs earnings cover is left open in this test. -/
namespace Talmud.ARestrictionAndAnExistingObligation
open Catalog

def paragraph10 : List String := ["המדיר", "את", "אשתו", "שלא", "תתקשט", "באחד", "מכל", "המינין", "יוציא", "ויתן", "כתובה", "ר'", "יוסי", "אומר", "בעניות", "שלא", "נתן", "קצבה", "ובעשירות", "שלשים", "יום:"]
def paragraph11 : List String := ["גמ׳", "וכיון", "דמשועבד", "לה", "היכי", "מצי", "מדיר", "לה", "כל", "כמיניה", "דמפקע", "לה", "לשיעבודה"]
def paragraph12 : List String := ["והתנן", "קונם", "שאיני", "עושה", "לפיך", "אינו", "צריך", "להפר", "אלמא", "כיון", "דמשעבדא", "ליה", "לאו", "כל", "כמינה", "דמפקע", "ליה", "לשיעבודיה", "הכא", "נמי", "כיון", "דמשועבד", "לה", "לאו", "כל", "כמיניה", "דמפקע", "לה", "לשיעבודה"]
def paragraph13 : List String := ["אלא", "מתוך", "שיכול", "לומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"]
def context70bp1 : List String := ["נעשה", "כאומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "ואם", "איתא", "להא", "דרב", "הונא", "אמר", "רב", "דא\"ר", "הונא", "אמר", "רב", "יכולה", "אשה", "שתאמר", "לבעלה", "איני", "ניזונת", "ואיני", "עושה", "קונם", "שאני", "עושה", "לפיך", "אמאי", "אינו", "צריך", "להפר", "לימא", "מתוך", "שיכולה", "לומר", "איני", "ניזונת", "ואיני", "עושה", "נעשה", "כמי", "שאומרת", "לו", "איני", "ניזונת", "ואיני", "עושה"]
def context70bp2 : List String := ["אלא", "לא", "תימא", "נעשה", "אלא", "באומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"]
def context70bp3 : List String := ["אי", "הכי", "פרנס", "למה", "לה", "בדלא", "ספקה", "אי", "בדלא", "ספקה", "הדר", "קושיין", "לדוכתיה", "א\"ר", "אשי", "במספקת", "לדברים", "גדולים", "ואינה", "מספקת", "לדברים", "קטנים"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def trigger (wealthy bounded : Bool) (days : Nat) :=
  if wealthy then 30 ≤ days else bounded = false
def vowAlone (bound vowed : Bool) := vowed && !bound
def proposed (canDirect directed : Bool) := canDirect || directed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 3 = ["יוסי", "אומר", "בעניות"]) else
  false

theorem term (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 5 = ["המדיר", "את", "אשתו", "שלא", "תתקשט"] ∧
     (words.drop 14).take 7 = ["בעניות", "שלא", "נתן", "קצבה", "ובעשירות", "שלשים", "יום:"]) ∧
    ((trigger true true n ∧ ¬ trigger false true n) ↔ 30 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [trigger]

theorem reciprocity (a b : Bool) :
    ((words.drop 22).take 7 = ["וכיון", "דמשועבד", "לה", "היכי", "מצי", "מדיר", "לה"] ∧
     (words.drop 43).take 9 = ["כיון", "דמשעבדא", "ליה", "לאו", "כל", "כמינה", "דמפקע", "ליה", "לשיעבודיה"]) ∧
    (vowAlone a true ≠ vowAlone b true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem actualInstruction (a d : Bool) :
    ((context70bp1.drop 0).take 7 = ["נעשה", "כאומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"] ∧
     (context70bp2.drop 0).take 11 = ["אלא", "לא", "תימא", "נעשה", "אלא", "באומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"] ∧
     (context70bp3.drop 15).take 7 = ["במספקת", "לדברים", "גדולים", "ואינה", "מספקת", "לדברים", "קטנים"] ∧
     (words.drop 63).take 9 = ["אלא", "מתוך", "שיכול", "לומר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך"]) ∧
    (proposed a d ≠ d ↔ a = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.ARestrictionAndAnExistingObligation
