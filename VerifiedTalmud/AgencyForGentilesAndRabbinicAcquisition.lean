import VerifiedTalmud.Catalog
/-! 71b:12–14. “Just as you are children of the covenant, so your agents”: agency needs both sides in the covenant, so Rav Ashi’s distinction is rejected as baseless; the first flag marks a Jewish principal. Though a gentile has no agency, he can acquire by rabbinic law, like a minor; the second flag marks that acquisition. -/
namespace Talmud.AgencyForGentilesAndRabbinicAcquisition
open Catalog

def paragraph12 : List String := ["איכא", "דאמרי", "אמר", "רב", "אשי", "כי", "אמרינן", "אין", "שליחות", "לנכרי", "הני", "מילי", "אינהו", "לדידן", "אבל", "אנן", "לדידהו", "הוינא", "להו", "שליח", "והא", "דרב", "אשי", "ברותא", "היא", "מ\"ש", "אינהו", "לדידן", "דלא", "דכתיב", "אתם", "גם", "אתם", "לרבות", "שלוחכם", "מה", "אתם", "בני", "ברית", "אף", "שלוחכם", "בני", "ברית"]
def paragraph13 : List String := ["אנן", "לדידהו", "נמי", "מה", "אתם", "בני", "ברית", "קאמר", "אלא", "הא", "דרב", "אשי", "ברותא", "היא"]
def paragraph14 : List String := ["רבינא", "אמר", "נהי", "דשליחות", "לנכרי", "לית", "ליה", "זכיה", "מדרבנן", "אית", "ליה", "מידי", "דהוי", "אקטן", "קטן", "לאו", "אף", "על", "גב", "דלית", "ליה", "שליחות"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev agencyValid (principalJewish agentJewish : Bool) := principalJewish && agentJewish
abbrev canAcquire (agency rabbinicAcquisition : Bool) := agency || rabbinicAcquisition

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 4 = ["אמר", "רב", "אשי", "כי"]) else
  if p = «ravina-(i)» then decide ((words.drop 57).take 3 = ["רבינא", "אמר", "נהי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 5 = ["כי", "אמרינן", "אין", "שליחות", "לנכרי"]) ∧
    (agencyValid false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 64).take 4 = ["זכיה", "מדרבנן", "אית", "ליה"]) ∧
    (canAcquire a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AgencyForGentilesAndRabbinicAcquisition
