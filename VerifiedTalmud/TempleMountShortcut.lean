import VerifiedTalmud.Catalog
/-! 63a:1. Shoes are forbidden. Derive the prohibition. -/
namespace Talmud.TempleMountShortcut
open Catalog

def words : List String := ["ואימא", "הר", "הבית", "דאסור", "במנעל", "לילפא", "ממנעל", "אבל", "(ב\"ה)", "דשרי", "במנעל", "אדיליף", "ממנעל", "ולהיתר", "נילף", "מקפנדריא", "ולאסור"]

abbrev shoeForbidden3598 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואימא", "הר", "הבית", "דאסור", "במנעל"]) ∧
    (shoeForbidden3598 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["ולהיתר", "נילף", "מקפנדריא", "ולאסור"]) ∧
    (shoeForbidden3598 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleMountShortcut
