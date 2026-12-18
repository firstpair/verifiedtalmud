import VerifiedTalmud.Catalog
/-! 33a:15. The flag says whether it is a house or city. House and city of possession. -/
namespace Talmud.HouseAndCityOfPossession
open Catalog

def words : List String := ["והתם", "מנלן", "דתניא", "(ויקרא", "כה,", "לג)", "ויצא", "ממכר", "שומע", "אני", "אפילו", "עבדיו", "מטלטליו", "ושטריו", "תלמוד", "לאמר", "בית", "ועיר", "אחוזתו"]

abbrev returns3054 (houseOrCity : Bool) : Bool := houseOrCity

theorem textualCase  :
    ((words.drop 8).take 6 = ["שומע", "אני", "אפילו", "עבדיו", "מטלטליו", "ושטריו"]) ∧
    (returns3054 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["תלמוד", "לאמר", "בית", "ועיר", "אחוזתו"]) ∧
    (returns3054 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseAndCityOfPossession
