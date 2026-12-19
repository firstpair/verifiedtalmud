import VerifiedTalmud.Catalog
/-! 68a:13. Damaged initially and disputed. Asked. -/
namespace Talmud.DamagedInitially
open Catalog

def words : List String := ["והא", "הכא", "דפגם", "מעיקרא", "ופליגי", "וכי", "תימא", "ה\"נ"]

abbrev disputed4157 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["והא", "הכא", "דפגם", "מעיקרא", "ופליגי"]) ∧
    (disputed4157 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["וכי", "תימא", "ה\"נ"]) ∧
    (disputed4157 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DamagedInitially
