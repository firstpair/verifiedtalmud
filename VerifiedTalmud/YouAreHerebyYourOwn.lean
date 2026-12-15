import VerifiedTalmud.Catalog
/-! 85b:3–4. It works only if it means entirely her own, not merely her own with regard to work. The flags mark the full sense and the sense of work. The phrase frees a slave, whose body the master owns; all the more it frees a wife, whose body her husband does not own. The flags mark an owned body and the phrase. -/
namespace Talmud.YouAreHerebyYourOwn
open Catalog

def paragraph3 : List String := ["אמר", "לה", "לאשה", "הרי", "את", "לעצמך", "מהו", "לגמרי", "קאמר", "לה", "או", "למלאכה", "קאמר", "לה"]
def paragraph4 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ת\"ש", "דתנן", "גופו", "של", "גט", "שחרור", "הרי", "את", "בת", "חורין", "הרי", "את", "לעצמך", "ומה", "עבדא", "דקני", "ליה", "גופיה", "כי", "א\"ל", "הרי", "את", "לעצמך", "קני", "גופיה", "אשה", "דלא", "קני", "גופה", "לא", "כ\"ש"]

def words : List String := paragraph3 ++ paragraph4
abbrev divorceEffective (entirely forWork : Bool) : Bool := entirely && !forWork
abbrev frees (bodyOwned saysOwn : Bool) : Bool := saysOwn

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 15).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 7 = ["לגמרי", "קאמר", "לה", "או", "למלאכה", "קאמר", "לה"]) ∧
    (divorceEffective true false = true ∧ divorceEffective e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 43).take 6 = ["אשה", "דלא", "קני", "גופה", "לא", "כ\"ש"]) ∧
    ((frees true s = true → frees false s = true) ∧ frees b true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.YouAreHerebyYourOwn
