import VerifiedTalmud.Catalog
/-! 31a:1. Myrtle. Myrtle called hoshana. -/
namespace Talmud.HoshanaMyrtle
open Catalog

def words : List String := ["הושענא", "מעיקרא", "נמי", "לאסא", "הושענא", "קרו", "ליה"]

abbrev myrtle3978 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["הושענא"]) ∧
    (myrtle3978 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 6 = ["מעיקרא", "נמי", "לאסא", "הושענא", "קרו", "ליה"]) ∧
    (myrtle3978 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoshanaMyrtle
