import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.PursuerSavedByLimb
/-! 57b:1. The continuation belongs to Rabbi Yonatan ben Shaul’s baraita quoted by Abaye at 57a:24. Join the negative clause to the conclusion without reading the latter in isolation. Use the two premises of the previous model solely to check the logical scope of the reported judgment. Neither premise alone implies the conclusion. -/
namespace Talmud.TheConclusionOfTheConditionalReport
open Catalog

def words : List String := ["נהרג", "עליו"]

abbrev prior1712 := Talmud.PursuerSavedByLimb.words
abbrev conclusion1712 := Talmud.PursuerSavedByLimb.liable
def inPassage (p : Person) : Bool := [«rabbi-yonatan-b-shaul»].contains p

theorem textualCase  :
    (inPassage «rabbi-yonatan-b-shaul» = true ∧
     (words.drop 0).take 2 = ["נהרג", "עליו"]) ∧
    (prior1712.drop (prior1712.length - 2) ++ words = ["ולא","הציל","נהרג","עליו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yonatan-b-shaul» = true ∧
     (words.drop 0).take 2 = ["נהרג", "עליו"]) ∧
    (conclusion1712 a false = false ∧ conclusion1712 false a = false ∧ conclusion1712 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheConclusionOfTheConditionalReport
