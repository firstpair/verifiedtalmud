import VerifiedTalmud.Catalog
/-! 21a:8. The flag says whether the owner uses the house for wood and straw. Only for such a storage house. -/
namespace Talmud.HouseForWoodAndStraw
open Catalog

def words : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דקא", "משתמש", "ביה", "בציבי", "ותיבנא"]

abbrev differs2451 (storage : Bool) : Bool := storage

theorem textualCase  :
    ((words.drop 0).take 2 = ["מאי", "בינייהו"]) ∧
    (differs2451 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["איכא", "בינייהו", "דקא", "משתמש", "ביה", "בציבי", "ותיבנא"]) ∧
    (differs2451 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseForWoodAndStraw
