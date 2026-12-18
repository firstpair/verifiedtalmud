import VerifiedTalmud.Catalog
/-! 4a:1. The flag says whether one follows the written form. It is written as a singular. -/
namespace Talmud.WrittenInTheSingular
open Catalog

def words : List String := ["ורבנן", "ירשיען", "כתיב"]

abbrev plural2773 (written : Bool) : Bool := !written

theorem textualCase  :
    ((words.drop 0).take 1 = ["ורבנן"]) ∧
    (plural2773 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["ירשיען", "כתיב"]) ∧
    (plural2773 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WrittenInTheSingular
