import VerifiedTalmud.Catalog
/-! 63b:10–12. The first flag marks a false claim of theft, the second an oath. As the other “laying of the hand” is with an oath, so here. One verse excludes a claim of loss: no double payment. -/
namespace Talmud.DoublePaymentOnlyWithAnOath
open Catalog

def paragraph10 : List String := ["דתניא", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "לשבועה", "אתה", "אומר", "לשבועה", "או", "אינו", "אלא", "לדין", "נאמר", "שליחות", "יד", "למטה", "ונאמר", "שליחות", "יד", "למעלה", "מה", "להלן", "לשבועה", "אף", "כאן", "לשבועה"]
def paragraph11 : List String := ["בשלמא", "למאן", "דאמר", "חד", "בגנב", "וחד", "בטוען", "טענת", "גנב", "היינו", "דכתיבי", "תרי", "קראי", "אלא", "למאן", "דאמר", "תרוייהו", "בטוען", "טענת", "גנב", "תרי", "קראי", "למה", "לי"]
def paragraph12 : List String := ["אמרי", "חד", "למעוטי", "טענת", "אבד"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev doublePay (claimedTheft swore : Bool) : Bool := claimedTheft && swore

theorem textualCase (t s : Bool) :
    ((words.drop 25).take 6 = ["מה", "להלן", "לשבועה", "אף", "כאן", "לשבועה"]) ∧
    (doublePay t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence  :
    ((words.drop 56).take 4 = ["חד", "למעוטי", "טענת", "אבד"]) ∧
    (doublePay false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoublePaymentOnlyWithAnOath
