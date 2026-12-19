import VerifiedTalmud.Catalog
/-! 101a:1. From. Not found. -/
namespace Talmud.ServiceVesselNotRedeemed
open Catalog

def words : List String := ["דמכלי", "שרת", "לא", "אשכחן", "דמיפריק"]

abbrev redeemed5313 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["דמכלי", "שרת"]) ∧
    (redeemed5313 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["לא", "אשכחן", "דמיפריק"]) ∧
    (redeemed5313 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ServiceVesselNotRedeemed
