import VerifiedTalmud.Catalog
/-! 66a:1. Changes and offspring. Difficult. -/
namespace Talmud.ChangesNotOffspring
open Catalog

def words : List String := ["הם", "ולא", "ולדותיהם", "הוא", "דאתא", "ובית", "הלל", "תרתי", "שמעית", "מינה", "הם", "ולא", "שינויהם", "הם", "ולא", "ולדותיהם", "ובית", "הלל", "הכתיב", "גם", "גם", "לבית", "הלל", "קשיא"]

abbrev difficult5240 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 6 = ["הם", "ולא", "שינויהם", "הם", "ולא", "ולדותיהם"]) ∧
    (difficult5240 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["גם", "לבית", "הלל", "קשיא"]) ∧
    (difficult5240 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChangesNotOffspring
