import VerifiedTalmud.Catalog
/-! 102b:6. Rav says an unclean bird is forbidden in any amount, alive or dead. All agree on an olive-bulk when it was strangled. That measure fits only a clean kind, so the text reads like a kalanita. -/
namespace Talmud.UncleanBirdAnyAmount
open Catalog

def words : List String := ["אימא", "סיפא", "חנקה", "ואכלה", "דברי", "הכל", "בכזית", "והא", "קלניתא", "עוף", "טמא", "הוא", "ואמר", "רב", "טמאה", "בין", "בחייה", "בין", "במיתתה", "במשהו", "אלא", "כעין", "קלניתא"]

abbrev anyAmount (uncleanBird alive : Bool) := uncleanBird
abbrev oliveMeasure (strangled cleanKind : Bool) := strangled && cleanKind

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 12).take 3 = ["ואמר", "רב", "טמאה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 15).take 5 = ["בין", "בחייה", "בין", "במיתתה", "במשהו"]) ∧
    (anyAmount true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["חנקה", "ואכלה", "דברי", "הכל", "בכזית"]) ∧
    (oliveMeasure true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncleanBirdAnyAmount
