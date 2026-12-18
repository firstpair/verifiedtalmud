import VerifiedTalmud.Catalog
/-! 44b:1. The flag says whether it is during the incense. During the incense. -/
namespace Talmud.OnlyDuringTheIncense
open Catalog

def words : List String := ["אלא", "בשעת", "הקטרה"]

abbrev restricted3265 (incense : Bool) : Bool := incense

theorem textualCase  :
    ((words.drop 0).take 1 = ["אלא"]) ∧
    (restricted3265 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["בשעת", "הקטרה"]) ∧
    (restricted3265 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyDuringTheIncense
