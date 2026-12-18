import VerifiedTalmud.Catalog
/-! 31b:14. The flag says whether it is the second washing. “Shall be pure” in any case. -/
namespace Talmud.PurifiedInAnyCase
open Catalog

def words : List String := ["אי", "מה", "להלן", "בעינן", "דעת", "כהן", "אף", "כאן", "בעינן", "דעת", "כהן", "ת\"ל", "(ויקרא", "יג,", "נח)", "וטהר", "מכל", "מקום"]

abbrev intentNeeded3280 (second : Bool) : Bool := !second

theorem textualCase  :
    ((words.drop 0).take 11 = ["אי", "מה", "להלן", "בעינן", "דעת", "כהן", "אף", "כאן", "בעינן", "דעת", "כהן"]) ∧
    (intentNeeded3280 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["וטהר", "מכל", "מקום"]) ∧
    (intentNeeded3280 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurifiedInAnyCase
