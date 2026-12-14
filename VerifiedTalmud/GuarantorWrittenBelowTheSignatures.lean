import VerifiedTalmud.Catalog
/-! 176a:9–12. He collects only from unsold property; the first flag marks a guarantee within the body of the document, the second one written below the signatures. He speaks where “so-and-so is guarantor” is written below the witnesses’ signatures; in the body it would bind sold property. -/
namespace Talmud.GuarantorWrittenBelowTheSignatures
open Catalog

def paragraph9 : List String := ["ור'", "יוחנן", "אמר", "אחד", "זה", "ואחד", "זה", "אינו", "גובה", "אלא", "מנכסים", "בני", "חורין", "ואף", "על", "גב", "דכתב", "ביה", "ופלוני", "ערב"]
def paragraph10 : List String := ["מתיב", "רבא", "עדים", "החתומין", "על", "שאילת", "שלום", "בגט", "פסול", "חיישינן", "שמא", "על", "שאילת", "שלום", "חתמו"]
def paragraph11 : List String := ["ואמר", "רבי", "אבהו", "לדידי", "מיפרשא", "ליה", "מיניה", "דרבי", "יוחנן", "שאילו", "פסול", "ושאילו", "כשר"]
def paragraph12 : List String := ["הכא", "נמי", "דכתב", "פלוני", "ערב"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev fromSoldProperty (guarantorInBody guarantorBelowSignatures : Bool) := guarantorInBody && !guarantorBelowSignatures

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 37).take 1 = ["אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 3).take 10 = ["אחד", "זה", "ואחד", "זה", "אינו", "גובה", "אלא", "מנכסים", "בני", "חורין"]) ∧
    (fromSoldProperty false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 48).take 5 = ["הכא", "נמי", "דכתב", "פלוני", "ערב"]) ∧
    (fromSoldProperty true false = true ∧ fromSoldProperty true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuarantorWrittenBelowTheSignatures
