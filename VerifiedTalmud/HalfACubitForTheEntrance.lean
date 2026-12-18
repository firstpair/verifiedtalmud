import VerifiedTalmud.Catalog
/-! 16a:9. The flag says whether one follows the Rabbis. Half a cubit through which the entrance shows. -/
namespace Talmud.HalfACubitForTheEntrance
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "רבנן", "הא", "איכא", "פלגא", "דאמתא", "דמתחזי", "ליה", "פיתחא", "בגוויה"]

abbrev visible2798 (rabbis : Bool) : Bool := rabbis

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "אי", "אמרת", "רבנן"]) ∧
    (visible2798 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["הא", "איכא", "פלגא", "דאמתא", "דמתחזי", "ליה", "פיתחא", "בגוויה"]) ∧
    (visible2798 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfACubitForTheEntrance
