import VerifiedTalmud.Catalog
/-! 41b:11–12. The first flag marks that he received the money, the second that the condition of witnesses learned in halakha was not met. The first flag marks the creditor’s admission, the second learned witnesses. His admission alone makes the repayment valid; Rav Naḥman adds that he and Rav Sheshet are such scholars. -/
namespace Talmud.RepaidBeforeTheWrongWitnesses
open Catalog

def paragraph11 : List String := ["אתא", "לקמיה", "דרב", "נחמן", "א\"ל", "אין", "קבולי", "קבלתינהו", "מיניה", "דרך", "פקדון", "ואמינא", "ליהוי", "גבאי", "פקדון", "עד", "דמתרמו", "בי", "תרי", "דתנו", "הלכתא", "ומקיים", "תנאיה"]
def paragraph12 : List String := ["א\"ל", "כיון", "דקא", "מודית", "דודאי", "שקלתינהו", "מיניה", "פרעון", "מעליא", "הוי", "אי", "אמרת", "לקיומי", "תנאיה", "זיל", "אייתינהו", "דהא", "אנא", "ורב", "ששת", "דתנינא", "הלכתא", "וספרא", "וספרי", "ותוספתא", "וכולא", "גמרא"]

def words : List String := paragraph11 ++ paragraph12
abbrev claimsDeposit (received conditionUnmet : Bool) := received && conditionUnmet
abbrev repaymentValid (admitsReceived scholarsPresent : Bool) := admitsReceived || scholarsPresent

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 3 = ["לקמיה", "דרב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 41).take 3 = ["ורב", "ששת", "דתנינא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 6).take 5 = ["קבולי", "קבלתינהו", "מיניה", "דרך", "פקדון"]) ∧
    (claimsDeposit true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 30).take 3 = ["פרעון", "מעליא", "הוי"]) ∧
    (repaymentValid true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RepaidBeforeTheWrongWitnesses
