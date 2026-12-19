import VerifiedTalmud.Catalog
/-! 11a:5. The flag says whether it is a meal offering. Not a slaughtered offering. -/
namespace Talmud.SinnersMealNotSacrifice
open Catalog

def words : List String := ["ולפרוך", "מה", "למנחת", "חוטא", "שכן", "אינה", "מין", "זבח"]

abbrev slaughtered3493 (mealOffering : Bool) : Bool := !mealOffering

theorem textualCase  :
    ((words.drop 0).take 1 = ["ולפרוך"]) ∧
    (slaughtered3493 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 7 = ["מה", "למנחת", "חוטא", "שכן", "אינה", "מין", "זבח"]) ∧
    (slaughtered3493 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinnersMealNotSacrifice
