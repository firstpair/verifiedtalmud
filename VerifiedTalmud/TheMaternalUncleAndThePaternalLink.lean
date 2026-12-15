import VerifiedTalmud.Catalog
/-! 21b:5. The first kinship flag denotes the father’s side and the second a paternal sibling relationship. Hold the classification of the two mixed cases fixed. The wife of the mother’s maternal brother is the open case. The comparison leaves the dilemma unresolved. -/
namespace Talmud.TheMaternalUncleAndThePaternalLink
open Catalog

def words : List String := ["איבעיא", "להו", "אשת", "אחי", "האם", "מן", "האם", "מהו", "אשת", "אחי", "האב", "מן", "האם", "ואשת", "אחי", "האם", "מן", "האב", "דאיכא", "צד", "אב", "הוא", "דגזרו", "רבנן", "אבל", "היכא", "דליכא", "צד", "אב", "לא", "גזרו", "בהו", "רבנן", "או", "דלמא", "ל\"ש"]

abbrev covered68 (broad parentFather sharedFather : Bool) := broad || parentFather || sharedFather

theorem textualCase (b : Bool) :
    ((words.drop 8).take 13 = ["אשת", "אחי", "האב", "מן", "האם", "ואשת", "אחי", "האם", "מן", "האב", "דאיכא", "צד", "אב"]) ∧
    (covered68 b true false = true ∧ covered68 b false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p s : Bool) :
    ((words.drop 2).take 6 = ["אשת", "אחי", "האם", "מן", "האם", "מהו"] ∧
     (words.drop 24).take 12 = ["אבל", "היכא", "דליכא", "צד", "אב", "לא", "גזרו", "בהו", "רבנן", "או", "דלמא", "ל\"ש"]) ∧
    ((covered68 true p s ≠ covered68 false p s) ↔ p = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

end Talmud.TheMaternalUncleAndThePaternalLink
