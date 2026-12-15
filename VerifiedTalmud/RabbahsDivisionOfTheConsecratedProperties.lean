import VerifiedTalmud.Catalog
/-! 79b:1–2. For a field or tree both flags are false. The reported agreement includes the property and its contents. Within the disputed pair, use the empty case only. Leave the question about full properties for the continuation. -/
namespace Talmud.RabbahsDivisionOfTheConsecratedProperties
open Catalog

def paragraph1 : List String := ["ואי", "בשדה", "ואילן", "אמאי", "מחליף", "אלא", "אמר", "רבה", "מחלוקת", "בבור", "ושובך", "אבל", "בשדה", "ואילן", "דברי", "הכל", "מועלין", "בהן", "ובמה", "שבתוכן"]
def paragraph2 : List String := ["ובבור", "ושובך", "בריקנין", "במאי", "פליגי", "ובמלאין", "במאי", "פליגי", "בריקנין", "פליגי", "בפלוגתא", "דרבי", "מאיר", "ורבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev disputed (cistern dovecote : Bool) := cistern || dovecote
abbrev meirQuestion (cistern dovecote empty : Bool) := disputed cistern dovecote && empty

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 1 = ["רבה"]) else
  if p = «rabbi-meir» then decide ((words.drop 31).take 2 = ["דרבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 5 = ["אמר", "רבה", "מחלוקת", "בבור", "ושובך"] ∧
     (words.drop 12).take 8 = ["בשדה", "ואילן", "דברי", "הכל", "מועלין", "בהן", "ובמה", "שבתוכן"]) ∧
    (disputed false false = false ∧ disputed true false = true ∧ disputed false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 6 = ["בריקנין", "פליגי", "בפלוגתא", "דרבי", "מאיר", "ורבנן"]) ∧
    (meirQuestion c (!c) e = e) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.RabbahsDivisionOfTheConsecratedProperties
