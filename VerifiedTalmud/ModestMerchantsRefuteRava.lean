import VerifiedTalmud.Catalog
/-! 26b:6–7. The first flag records intent to benefit from the shade or the rain; the second that the benefit could be avoided by carrying the garment on a stick like the modest ones. Here the benefit was avoidable and unintended, and the Mishnah still permits it, while the first version forbids it. -/
namespace Talmud.ModestMerchantsRefuteRava
open Catalog

def paragraph6 : List String := ["ת\"ש", "מוכרי", "כסות", "מוכרין", "כדרכן", "ובלבד", "שלא", "יתכוין", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "והצנועין", "מפשילין", "לאחוריהם", "במקל"]
def paragraph7 : List String := ["והא", "הכא", "דאפשר", "למעבד", "כצנועין", "וכי", "לא", "מכוין", "שרי", "תיובתא", "למאן", "דמתני", "לישנא", "קמא", "דרבא", "תיובתא:"]

def words : List String := paragraph6 ++ paragraph7
abbrev mishnaPermits (intendsBenefit avoidable : Bool) := !intendsBenefit
abbrev ravaFirstVersion (intendsBenefit avoidable : Bool) := !intendsBenefit && !avoidable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 31).take 2 = ["קמא", "דרבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["ובלבד", "שלא", "יתכוין", "בחמה", "מפני", "החמה"]) ∧
    (mishnaPermits false a = true ∧ mishnaPermits true a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 27).take 6 = ["תיובתא", "למאן", "דמתני", "לישנא", "קמא", "דרבא"]) ∧
    (ravaFirstVersion false true ≠ mishnaPermits false true ∧ (ravaFirstVersion i a = true → mishnaPermits i a = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.ModestMerchantsRefuteRava
