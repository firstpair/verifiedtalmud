import VerifiedTalmud.Catalog
/-! 5b:1, 5b:4. Rav Mesharshiya reports Rava’s reading. On the subsequent common-factor route using Pit, isolate the objection from initial liability against inferring Horn. The alternative answer invokes intent to harm. Use Horn as the example. Assume sufficient value in the animal, an even positive loss and a flag for forewarning. Separate the half and full assessments. -/
namespace Talmud.WhyEnumerateDamages
open Catalog

def paragraph1 : List String := ["לכתוב", "רחמנא", "תרתי", "ותיתי", "אידך", "מינייהו", "הדר", "אמר", "חדא", "מתרתי", "לא", "אתי"]
def paragraph4 : List String := ["אלא", "למאי", "הלכתא", "כתבינהו", "רחמנא", "להלכותיהן"]

def words : List String := paragraph1 ++ paragraph4
def context5ap19 : List String := ["ולא", "זה", "וזה", "שיש", "בהן", "רוח", "חיים", "מאי", "קאמר", "אמר", "רב", "משרשיא", "משמיה", "דרבא", "הכי", "קאמר"]
def context5bp2 : List String := ["אמר", "רבא", "וכולהו", "כי", "שדית", "בור", "בינייהו", "אתיא", "כולהו", "במה", "הצד", "לבר", "מקרן", "משום", "דאיכא", "למיפרך", "מה", "לכולהו", "שכן", "מועדין", "מתחילתן"]
def context5bp5 : List String := ["קרן", "לחלק", "בין", "תמה", "למועדת"]
def commonRoute (pit horn intentionalReply : Bool) := pit && (!horn || intentionalReply)
def hornPayment (warned loss : Nat) := if warned = 0 then loss / 2 else loss
def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((context5ap19.drop 9).take 3 = ["אמר", "רב", "משרשיא"]) else
  if p = «rava» then decide ((context5ap19.drop 12).take 2 = ["משמיה", "דרבא"]) else
  false

theorem necessaryQualification (rep : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["הדר", "אמר", "חדא", "מתרתי", "לא", "אתי"]) ∧
    (((context5bp2.drop 3).take 4 = ["כי", "שדית", "בור", "בינייהו"]) ∧ (commonRoute true false rep = true ∧ commonRoute true true rep = rep)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases rep <;> decide

theorem specificLaw (n : Nat) :
    ((words.drop 15).take 3 = ["כתבינהו", "רחמנא", "להלכותיהן"]) ∧
    (((context5bp5.drop 0).take 5 = ["קרן", "לחלק", "בין", "תמה", "למועדת"]) ∧ (0 < n → hornPayment 0 (2*n) < hornPayment 1 (2*n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [hornPayment]
  omega

end Talmud.WhyEnumerateDamages
