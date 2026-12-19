import VerifiedTalmud.Catalog
/-! 52a:14. The flag says whether there is a mortar. Pestle and mortar. -/
namespace Talmud.PestleAndMortar
open Catalog

def words : List String := ["התם", "בוכנא", "בלא", "אסיתא", "הכא", "בוכנא", "ואסיתא"]

abbrev both3758 (mortar : Bool) : Bool := mortar

theorem textualCase  :
    ((words.drop 0).take 4 = ["התם", "בוכנא", "בלא", "אסיתא"]) ∧
    (both3758 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["הכא", "בוכנא", "ואסיתא"]) ∧
    (both3758 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PestleAndMortar
