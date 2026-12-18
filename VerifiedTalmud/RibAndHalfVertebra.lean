import VerifiedTalmud.Catalog
/-! 52a:10. The flag says whether half the vertebra came with the rib. No. -/
namespace Talmud.RibAndHalfVertebra
open Catalog

def words : List String := ["והא", "צלע", "וחוליא", "קאמר", "צלע", "וחצי", "חוליא"]

abbrev tereifa2308 (halfVertebra : Bool) := halfVertebra

theorem textualCase  :
    ((words.drop 4).take 3 = ["צלע", "וחצי", "חוליא"]) ∧
    (tereifa2308 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 4 = ["והא", "צלע", "וחוליא", "קאמר"]) ∧
    (tereifa2308 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RibAndHalfVertebra
