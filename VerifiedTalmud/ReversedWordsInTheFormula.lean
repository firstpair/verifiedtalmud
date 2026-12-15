import VerifiedTalmud.Catalog
/-! 67a:8–9. Check the reversal in the transmitted formula, making no claim about its efficacy. Count the two additional words specifying the location before the second cue. -/
namespace Talmud.ReversedWordsInTheFormula
open Catalog

def paragraph8 : List String := ["לשידא", "לימא", "הכי", "הוית", "דפקיק", "דפקיק", "הוית", "ליטא", "תבור", "ומשומת", "בר", "טיט", "בר", "טמא", "בר", "טינא", "כשמגז", "מריגז", "ואיסטמאי"]
def paragraph9 : List String := ["לשידא", "דבית", "הכסא", "לימא", "הכי", "אקרקפי", "דארי", "ואאוסי", "דגורייתא", "אשכחתון", "לשידאי", "בר", "שיריקא", "פנדא", "במישרא", "דכרתי", "חבטיה", "בלועא", "דחמרא", "חטרתיה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev opening := (paragraph8.drop 3).take 4
abbrev cue := ["לימא","הכי"]

theorem textualCase  :
    ((words.drop 3).take 4 = ["הוית", "דפקיק", "דפקיק", "הוית"]) ∧
    (opening.drop 2 = (opening.take 2).reverse ∧ opening[0]! ≠ opening[1]!) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["לשידא", "לימא", "הכי"] ∧
     (words.drop 19).take 5 = ["לשידא", "דבית", "הכסא", "לימא", "הכי"]) ∧
    ((paragraph8.drop 1).take 2 = cue ∧ (paragraph9.drop 3).take 2 = cue ∧ (paragraph9.drop 1).take 2 ≠ cue) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReversedWordsInTheFormula
