import VerifiedTalmud.Catalog
/-! 61a:18. Yes. Rabbi Yochanan. -/
namespace Talmud.RabbiYochananSaid
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן"]

abbrev speaks4624 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaks4624 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 2 = ["רבי", "יוחנן"]) ∧
    (speaks4624 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiYochananSaid
