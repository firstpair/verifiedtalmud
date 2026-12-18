import VerifiedTalmud.Catalog
import VerifiedTalmud.BiersOfWomenInTheStreet
/-! 27b:19. The qualification continues at 28a:1. Compare permission to set down a bier under their reading with Rabbi Elazar’s broader prohibition at 28a:2. The variable records death in childbirth. Restrict attention to the women’s biers in this passage. A false result denotes withholding permission. -/
namespace Talmud.HowTheSagesOfNehardeaReadNever
open Catalog

def words : List String := ["ולא", "של", "נשים", "לעולם", "מפני", "הכבוד:", "אמרי", "נהרדעי", "לא", "שנו"]

abbrev allowed1689 := Talmud.BiersOfWomenInTheStreet.bierSetDown

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["ולא", "של", "נשים", "לעולם", "מפני", "הכבוד:"] ∧
     (words.drop 6).take 4 = ["אמרי", "נהרדעי", "לא", "שנו"]) ∧
    (allowed1689 false c ≠ allowed1689 true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 4).take 4 = ["מפני", "הכבוד:", "אמרי", "נהרדעי"]) ∧
    ((allowed1689 false c = false ∧ allowed1689 true c = false) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.HowTheSagesOfNehardeaReadNever
