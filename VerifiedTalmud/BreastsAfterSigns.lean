import VerifiedTalmud.Catalog
/-! 48b:1. You did not retract. Also not. -/
namespace Talmud.BreastsAfterSigns
open Catalog

def words : List String := ["איכרפו", "דדיך", "לא", "הדרת", "בך", "אישתדו", "דדיך", "נמי", "לא", "הדרת", "בך"]

abbrev retract3829 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["איכרפו", "דדיך", "לא", "הדרת", "בך"]) ∧
    (retract3829 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["אישתדו", "דדיך", "נמי", "לא", "הדרת", "בך"]) ∧
    (retract3829 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreastsAfterSigns
