import VerifiedTalmud.Catalog
/-! 82a:9–10. To shame them. The first flag marks an impure priest, the second a pampered one who would never be suspected of leaving to work; the shame applies to every impure priest. Rava’s reason is to avert suspicion that they skip the service for their own work, which does not apply to pampered priests; so the two reasons differ for them. -/
namespace Talmud.ImpurePriestsAtTheEasternGate
open Catalog

def paragraph9 : List String := ["תנן", "התם", "ראש", "המעמד", "היה", "מעמיד", "את", "הטמאין", "על", "שער", "המזרח", "מ\"ט", "אמר", "רב", "יוסף", "כדי", "לביישן", "רבא", "אמר", "מפני", "החשד"]
def paragraph10 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "מפנקי", "אי", "נמי", "דקא", "גדיל", "שישורא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev standRavYosef (impure pampered : Bool) : Bool := impure
abbrev standRava (impure pampered : Bool) : Bool := impure && !pampered

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «rava» then decide ((words.drop 17).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["אמר", "רב", "יוסף", "כדי", "לביישן"]) ∧
    (standRavYosef true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 23).take 3 = ["איכא", "בינייהו", "מפנקי"]) ∧
    (standRavYosef true true = true ∧ standRava true true = false ∧ standRava true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurePriestsAtTheEasternGate
