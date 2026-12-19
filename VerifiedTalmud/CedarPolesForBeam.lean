import VerifiedTalmud.Catalog
/-! 67b:3. Glossed. Cedar poles. -/
namespace Talmud.CedarPolesForBeam
open Catalog

def words : List String := ["גמ׳", "ים", "טלפחא", "ממל", "א\"ר", "אבא", "בר", "ממל", "מפרכתא", "בתולות", "א\"ר", "יוחנן", "כלונסות", "של", "ארז", "שמעמידין", "בהן", "את", "הקורה", "עבירים", "כבשי", "גלגל", "חומרתא", "קורה", "קורה"]

abbrev glossed5302 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 2 = ["מפרכתא", "בתולות"]) ∧
    (glossed5302 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 7 = ["כלונסות", "של", "ארז", "שמעמידין", "בהן", "את", "הקורה"]) ∧
    (glossed5302 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CedarPolesForBeam
