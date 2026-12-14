import VerifiedTalmud.Catalog
/-! 29a:1–4. The first flag says the woman is forbidden by a prohibition from a mitzva, the second that she is a forbidden relative. The decree follows the general case of a prohibition from a mitzva. People know the laws of forbidden relatives well and they are publicised. Whatever the first flag, a forbidden relative needs no ḥalitza. -/
namespace Talmud.SistersAndTheProhibitionOfMitzva
open Catalog

def paragraph1 : List String := ["והא", "א\"ר", "שמעון", "שתי", "אחיות", "לא", "חולצות", "ולא", "מתייבמות"]
def paragraph2 : List String := ["גזירה", "משום", "איסור", "מצוה", "דעלמא"]
def paragraph3 : List String := ["הא", "תינח", "איהי", "אחותה", "מאי", "איכא", "למימר", "גזירה", "אחותה", "משום", "לתא", "דידה"]
def paragraph4 : List String := ["והא", "גבי", "ערוה", "לא", "גזרינן", "שאני", "ערוה", "דמגמר", "גמירי", "לה", "אינשי", "וקלא", "אית", "לה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev chalitzaRequired (prohibitionOfMitzva erva : Bool) := prohibitionOfMitzva && !erva

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["שמעון", "שתי", "אחיות"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 5 = ["גזירה", "משום", "איסור", "מצוה", "דעלמא"]) ∧
    (chalitzaRequired true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 6 = ["שאני", "ערוה", "דמגמר", "גמירי", "לה", "אינשי"]) ∧
    (chalitzaRequired p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SistersAndTheProhibitionOfMitzva
