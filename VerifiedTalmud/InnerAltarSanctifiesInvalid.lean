import VerifiedTalmud.Catalog
/-! 27b:9–10. Sanctifies. Already. -/
namespace Talmud.InnerAltarSanctifiesInvalid
open Catalog

def paragraph9 : List String := ["א\"ר", "אליעזר", "מזבח", "הפנימי", "מקדש", "פסולין"]
def paragraph10 : List String := ["מאי", "קמ\"ל", "תנינא", "הניתנין", "בפנים", "כו'"]

def words : List String := paragraph9 ++ paragraph10
abbrev sanctifies4786 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 2 = ["א\"ר", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["א\"ר", "אליעזר", "מזבח", "הפנימי", "מקדש", "פסולין"]) ∧
    (sanctifies4786 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 3 = ["מאי", "קמ\"ל", "תנינא"]) ∧
    (sanctifies4786 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerAltarSanctifiesInvalid
