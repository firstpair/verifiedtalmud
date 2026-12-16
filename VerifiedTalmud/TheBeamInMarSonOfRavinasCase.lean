import VerifiedTalmud.Catalog
/-! 141a:14. Mar son of Ravina is the authority under discussion. The question asks what surface may be used for wiping one’s foot. The answer places the specified surface after the repeated verb and pronoun. It gives a beam as an available option. -/
namespace Talmud.TheBeamInMarSonOfRavinasCase
open Catalog

def words : List String := ["למר", "בריה", "דרבינא", "במאי", "מקנחי", "ליה", "מקנחי", "ליה", "בקורה"]

abbrev reply117 := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 0).take 3 = ["למר", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 0).take 6 = ["למר", "בריה", "דרבינא", "במאי", "מקנחי", "ליה"]) ∧
    ((words.drop 4).take 2 = reply117.take 2 ∧ words[3]? = some "במאי") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 6).take 3 = ["מקנחי", "ליה", "בקורה"]) ∧
    (reply117.drop 2 = ["בקורה"] ∧ words[3]!.toList.head? = words[8]!.toList.head?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBeamInMarSonOfRavinasCase
