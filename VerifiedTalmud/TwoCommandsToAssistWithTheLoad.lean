import VerifiedTalmud.Catalog
/-! 32a:17. The objection tests a complete denial of a loading duty against the parallel commands. The first citation ends with the requirement of acting with him. The second citation changes the verb but repeats the same closing expression. The argument still leaves the terms of assistance to be distinguished. -/
namespace Talmud.TwoCommandsToAssistWithTheLoad
open Catalog

def words : List String := ["מצוה", "מן", "התורה", "לפרוק", "אבל", "לא", "לטעון:", "מאי", "אבל", "לא", "לטעון", "אילימא", "אבל", "לא", "לטעון", "כלל", "מאי", "שנא", "פריקה", "דכתיב", "עזב", "תעזב", "עמו", "טעינה", "נמי", "הכתיב", "(דברים", "כב,", "ד)", "הקם", "תקים", "עמו"]

abbrev unload122 := (words.drop 20).take 3
abbrev load122 := words.drop 29

theorem textualCase  :
    ((words.drop 11).take 5 = ["אילימא", "אבל", "לא", "לטעון", "כלל"] ∧
     (words.drop 16).take 7 = ["מאי", "שנא", "פריקה", "דכתיב", "עזב", "תעזב", "עמו"]) ∧
    (unload122 = ["עזב","תעזב","עמו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["טעינה", "נמי", "הכתיב"] ∧
     (words.drop 29).take 3 = ["הקם", "תקים", "עמו"]) ∧
    (load122.getLast? = unload122.getLast? ∧ load122.head? ≠ unload122.head? ∧ load122.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCommandsToAssistWithTheLoad
