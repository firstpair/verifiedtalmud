import VerifiedTalmud.Catalog
/-! 23a:3. No oil. Not fixed oil. -/
namespace Talmud.NoOilLikeOthers
open Catalog

def words : List String := ["והכתיב", "(ויקרא", "ה,", "יא)", "לא", "ישים", "עליה", "שמן", "ולא", "יתן", "עליה", "לבונה", "ההוא", "שלא", "יקבע", "לה", "שמן", "כחברותיה"]

abbrev fixedOil4213 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 8 = ["לא", "ישים", "עליה", "שמן", "ולא", "יתן", "עליה", "לבונה"]) ∧
    (fixedOil4213 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["ההוא", "שלא", "יקבע", "לה", "שמן", "כחברותיה"]) ∧
    (fixedOil4213 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoOilLikeOthers
