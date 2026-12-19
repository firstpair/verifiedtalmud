import VerifiedTalmud.Catalog
/-! 32b:13. Forbidden from another’s food by vow. May not lend food-preparation utensils. -/
namespace Talmud.VowUtensilsRestriction
open Catalog

def words : List String := ["המודר", "מאכל", "מחבירו", "לא", "ישאילנו", "כו'"]

abbrev mayLend4458 (foodPrepUtensil : Bool) : Bool := !foodPrepUtensil

theorem textualCase  :
    ((words.drop 0).take 3 = ["המודר", "מאכל", "מחבירו"]) ∧
    (mayLend4458 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["לא", "ישאילנו", "כו'"]) ∧
    (mayLend4458 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowUtensilsRestriction
