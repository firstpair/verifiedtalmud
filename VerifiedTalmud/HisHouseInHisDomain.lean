import VerifiedTalmud.Catalog
/-! 69b:9–10. Asked. In his domain. -/
namespace Talmud.HisHouseInHisDomain
open Catalog

def paragraph9 : List String := ["ומאי", "חזית", "דאזיל", "בתר", "ההיא", "סתמא", "ליעביד", "כי", "האי", "סתמא", "דצנועין"]
def paragraph10 : List String := ["משום", "דמסייע", "ליה", "קרא", "(ויקרא", "כז,", "יד)", "ואיש", "כי", "יקדיש", "את", "ביתו", "קדש", "לה'", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]

def words : List String := paragraph9 ++ paragraph10
abbrev domain4820 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומאי", "חזית", "דאזיל", "בתר", "ההיא", "סתמא"]) ∧
    (domain4820 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 6 = ["מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"]) ∧
    (domain4820 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisHouseInHisDomain
