import VerifiedTalmud.Catalog
/-! 52a:1. The verse about the priest’s daughter. The Gemara asks. -/
namespace Talmud.ProfanesHerFather
open Catalog

def words : List String := ["האי", "(ויקרא", "כא,", "ט)", "את", "אביה", "היא", "מחללת", "מאי", "דריש", "ביה"]

abbrev asked3504 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["האי"]) ∧
    (asked3504 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["מאי", "דריש", "ביה"]) ∧
    (asked3504 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProfanesHerFather
