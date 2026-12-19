import VerifiedTalmud.Catalog
/-! 14a:1. Planted in every generation. The brazen of each generation. -/
namespace Talmud.PlantedInEachGeneration
open Catalog

def words : List String := ["קודם", "שנברא", "העולם", "ולא", "נבראו", "עמד", "הקב\"ה", "ושתלן", "בכל", "דור", "ודור", "והן", "הן", "עזי", "פנים", "שבדור"]

abbrev brazen3599 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["קודם", "שנברא", "העולם", "ולא", "נבראו"]) ∧
    (brazen3599 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["והן", "הן", "עזי", "פנים", "שבדור"]) ∧
    (brazen3599 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlantedInEachGeneration
