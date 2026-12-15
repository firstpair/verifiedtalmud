import VerifiedTalmud.Catalog
/-! 14b:16. Order the reporting chain as spoken and keep it separate from the pair said to agree. The first authority’s ruling has already been stated. Leave the following citation to the next page. -/
namespace Talmud.ReportersAndTheTwoComparedAuthorities
open Catalog

def words : List String := ["גמ׳", "א\"ר", "אלעזר", "א\"ר", "הושעיא", "ר'", "יוחנן", "בן", "נורי", "וסומכוס", "אמרו", "דבר", "אחד", "ר'", "יוחנן", "בן", "נורי", "הא", "דאמרן", "סומכוס", "מאי", "היא", "דתנן"]

abbrev transmission := [«rabbi-elazar-b-pedat», «rabbi-oshaya»]
abbrev compared := [«rabbi-yohanan-b-nuri», «sumkhos»]
abbrev pendingEvidence := compared.drop 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 1 = ["הושעיא"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 6).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «sumkhos» then decide ((words.drop 9).take 1 = ["וסומכוס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 1).take 4 = ["א\"ר", "אלעזר", "א\"ר", "הושעיא"] ∧
     (words.drop 5).take 8 = ["ר'", "יוחנן", "בן", "נורי", "וסומכוס", "אמרו", "דבר", "אחד"]) ∧
    ((transmission ++ compared).Nodup ∧ transmission.length = compared.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 13).take 10 = ["ר'", "יוחנן", "בן", "נורי", "הא", "דאמרן", "סומכוס", "מאי", "היא", "דתנן"]) ∧
    (pendingEvidence = [«sumkhos»] ∧ «rabbi-yohanan-b-nuri» ∉ pendingEvidence) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReportersAndTheTwoComparedAuthorities
