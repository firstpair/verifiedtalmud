import VerifiedTalmud.Catalog
/-! 13b:1. No forced sale. You buy or I sell does not apply. -/
namespace Talmud.DivideOrBuyNotPossible
open Catalog

def words : List String := ["קח", "לך", "עבדים", "וירחצו", "במרחץ", "קח", "לך", "זיתים", "ובא", "ועשה", "בבית", "הבד", "התם", "נמי", "גוד", "איכא", "אגוד", "ליכא"]

abbrev forced3627 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["קח", "לך", "עבדים", "וירחצו", "במרחץ"]) ∧
    (forced3627 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["התם", "נמי", "גוד", "איכא", "אגוד", "ליכא"]) ∧
    (forced3627 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivideOrBuyNotPossible
