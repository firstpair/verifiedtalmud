import VerifiedTalmud.Catalog
/-! 131a:1. Houses, no courtyards. Houses as closed. -/
namespace Talmud.HousesWithoutCourtyards
open Catalog

def words : List String := ["בתים", "וחצרות", "פתוחין", "לתוכו", "והכא", "בתים", "איכא", "חצרות", "ליכא", "כי", "לא", "עירבו", "נמי", "ליחזינהו", "להני", "בתים", "כמאן", "דסתימי", "דמו", "וחצרות", "איכא", "ובתים", "ליכא"]

abbrev closed4228 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 5 = ["והכא", "בתים", "איכא", "חצרות", "ליכא"]) ∧
    (closed4228 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["ליחזינהו", "להני", "בתים", "כמאן", "דסתימי", "דמו"]) ∧
    (closed4228 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HousesWithoutCourtyards
