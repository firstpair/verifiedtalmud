import VerifiedTalmud.Catalog
/-! 27b:1, 27b:2–5, 27b:6–7, 27b:8–9, 27b:10–11. Assume adequate distinguishing signs. The proposed rabbinic ordinance reaches property only. The two possible sources of authority disagree in the nonmonetary case. The claimant requirement may explain the cloak. The saddle and fraud inquiry can be supported by witnesses. With the alternative witness basis available, success alone cannot distinguish the two views about marks. A generic height description lacks specificity. Clothing may be borrowed even if distinctive. Each flaw defeats this proposed means of identifying a deceased person. Take saddles to be fitted to their animals and not normally lent. Ordinary clothing colors can also fail for lack of specificity even without a loan. Within the five object types compared here the purse, wallet and ring join the saddle on the side not customarily lent. This removes one objection, without establishing identity from an arbitrary container. -/
namespace Talmud.IdentifyingMarksAndLoanableObjects
open Catalog

def paragraph1 : List String := ["לאהדורי", "גט", "אשה", "בסימנים", "אי", "אמרת", "דאוריית'", "מהדרינן", "ואי", "אמרת", "דרבנן", "כי", "עבוד", "רבנן", "תקנתא", "בממונא", "אבל", "באיסורא", "לא", "עבוד", "רבנן", "תקנתא"]
def paragraph2 : List String := ["ת\"ש", "אף", "השמלה", "היתה", "בכלל", "כל", "אלו", "ולמה", "יצאת", "להקיש", "אליה", "ולומר", "לך", "מה", "שמלה", "מיוחדת", "שיש", "לה", "סימנין", "ויש", "לה", "תובעין", "חייב", "להכריז", "אף", "כל", "דבר", "שיש", "לו", "סימנין", "ויש", "לו", "תובעין", "חייב", "להכריז", "תנא", "תובעין", "אצטריכא", "ליה", "סימנין", "כדי", "נסבא"]
def paragraph3 : List String := ["ת\"ש", "חמור", "בסימני", "אוכף", "אימא", "בעדי", "אוכף"]
def paragraph4 : List String := ["ת\"ש", "(דברים", "כב,", "ב)", "והיה", "עמך", "עד", "דרוש", "אחיך", "אותו", "וכי", "תעלה", "על", "דעתך", "שיתננו", "לו", "קודם", "שידרשנו", "אלא", "דרשהו", "אם", "רמאי", "הוא", "או", "אינו", "רמאי"]
def paragraph5 : List String := ["מאי", "לאו", "בסימנין", "לא", "בעדים"]
def paragraph6 : List String := ["ת\"ש", "אין", "מעידין", "אלא", "על", "פרצוף", "הפנים", "עם", "החוטם", "אע\"פ", "שיש", "סימנין", "בגופו", "ובכליו"]
def paragraph7 : List String := ["שמע", "מינה", "סימנין", "לאו", "דאורייתא", "אמרי", "גופו", "דארוך", "וגוץ", "כליו", "דחיישינן", "לשאלה"]
def paragraph8 : List String := ["אי", "חיישינן", "לשאלה", "חמור", "בסימני", "אוכף", "היכי", "מהדרינן", "אמרי", "אוכף", "לא", "שאולי", "אינשי", "אוכפא", "משום", "דמסקב", "ליה", "לחמרא"]
def paragraph9 : List String := ["איבעית", "אימא", "כליו", "בחיורי", "ובסומקי"]
def paragraph10 : List String := ["אלא", "הא", "דתניא", "מצאו", "קשור", "בכיס", "או", "בארנקי", "ובטבעת", "או", "שמצאו", "בין", "כליו", "אפילו", "לזמן", "מרובה", "כשר", "ואי", "ס\"ד", "חיישינן", "לשאלה", "כי", "מצאו", "קשור", "בכיס", "אמאי", "כשר", "ניחוש", "לשאלה"]
def paragraph11 : List String := ["אמרי", "כיס", "וארנקי", "וטבעת", "לא", "משאלי", "אינשי", "כיס", "וארנקי", "משום", "דמסמני", "וטבעת", "משום", "דמזייף"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context27ap24 : List String := ["איבעיא", "להו", "סימנין", "דאורייתא", "או", "דרבנן", "מאי", "נפקא", "מינה"]
def sufficient (torah property : Bool) := torah || property
def alternative (useMarks witnesses : Bool) := useMarks || witnesses
def reliable (specific loanRisk : Bool) := specific && !loanRisk
inductive Object where
  | clothing | saddle | purse | wallet | ring
  deriving DecidableEq
def loans (o : Object) := o == .clothing

theorem difference (p : Bool) :
    ((words.drop 0).take 4 = ["לאהדורי", "גט", "אשה", "בסימנים"] ∧
     (words.drop 11).take 5 = ["כי", "עבוד", "רבנן", "תקנתא", "בממונא"]) ∧
    (((context27ap24.drop 2).take 4 = ["סימנין", "דאורייתא", "או", "דרבנן"]) ∧ (sufficient true p ≠ sufficient false p ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem witnesses (m : Bool) :
    ((words.drop 58).take 6 = ["תובעין", "אצטריכא", "ליה", "סימנין", "כדי", "נסבא"] ∧
     (words.drop 68).take 3 = ["אימא", "בעדי", "אוכף"] ∧
     (words.drop 90).take 4 = ["דרשהו", "אם", "רמאי", "הוא"] ∧
     (words.drop 97).take 5 = ["מאי", "לאו", "בסימנין", "לא", "בעדים"]) ∧
    (alternative m true = true ∧ alternative m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem quality  :
    ((words.drop 107).take 4 = ["פרצוף", "הפנים", "עם", "החוטם"] ∧
     (words.drop 122).take 6 = ["גופו", "דארוך", "וגוץ", "כליו", "דחיישינן", "לשאלה"]) ∧
    (reliable false false = false ∧ reliable true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem saddle  :
    ((words.drop 137).take 4 = ["אוכף", "לא", "שאולי", "אינשי"] ∧
     (words.drop 148).take 3 = ["כליו", "בחיורי", "ובסומקי"]) ∧
    (reliable true (loans .saddle) = true ∧ reliable true (loans .clothing) = false ∧ reliable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem attached (o : Object) :
    ((words.drop 154).take 6 = ["מצאו", "קשור", "בכיס", "או", "בארנקי", "ובטבעת"] ∧
     (words.drop 181).take 6 = ["כיס", "וארנקי", "וטבעת", "לא", "משאלי", "אינשי"]) ∧
    (loans o = false ↔ o = .saddle ∨ o = .purse ∨ o = .wallet ∨ o = .ring) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.IdentifyingMarksAndLoanableObjects
