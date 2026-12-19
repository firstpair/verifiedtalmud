import VerifiedTalmud.Catalog
/-! 85b:2. Nothing. Nothing. -/
namespace Talmud.YouAreFreeMeansNothing
open Catalog

def words : List String := ["גמ׳", "פשיטא", "אמר", "לה", "לאשתו", "הרי", "את", "בת", "חורין", "לא", "אמר", "ולא", "כלום", "אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם", "לא", "אמר", "ולא", "כלום"]

abbrev effective3989 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 11 = ["אמר", "לה", "לאשתו", "הרי", "את", "בת", "חורין", "לא", "אמר", "ולא", "כלום"]) ∧
    (effective3989 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 12 = ["אמר", "לה", "לשפחתו", "הרי", "את", "מותרת", "לכל", "אדם", "לא", "אמר", "ולא", "כלום"]) ∧
    (effective3989 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YouAreFreeMeansNothing
