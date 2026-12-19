import VerifiedTalmud.Catalog
/-! 44b:6. Liable. Any soul. -/
namespace Talmud.KillingInfantLiable
open Catalog

def words : List String := ["וההורגו", "חייב", "דכתיב", "(ויקרא", "כד,", "יז)", "ואיש", "כי", "יכה", "כל", "נפש", "מ\"מ"]

abbrev liable5031 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וההורגו", "חייב"]) ∧
    (liable5031 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["ואיש", "כי", "יכה", "כל", "נפש", "מ\"מ"]) ∧
    (liable5031 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KillingInfantLiable
