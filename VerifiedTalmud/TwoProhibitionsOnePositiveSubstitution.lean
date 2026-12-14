import VerifiedTalmud.Catalog
/-! 4b:4–6. The numbers count the prohibitions and the positive commands attached to the act. A prohibition that one positive command can rectify carries no lashes. Substitution violates two prohibitions, “he shall not exchange it” and “nor substitute it”, and has only one positive command; one positive command cannot uproot two prohibitions. Abaye’s name is written with an abbreviated “said to him”. -/
namespace Talmud.TwoProhibitionsOnePositiveSubstitution
open Catalog

def paragraph4 : List String := ["יתיב", "רב", "דימי", "וקאמר", "לה", "להא", "שמעתא", "א\"ל", "אביי", "וכל", "לאו", "שניתק", "לעשה", "לא", "לקי"]
def paragraph5 : List String := ["והא", "מימר", "דלאו", "שניתק", "לעשה", "הוא", "ולקי", "דתנן", "לא", "שאדם", "רשאי", "להמיר", "אלא", "שאם", "המיר", "מומר", "וסופג", "את", "הארבעים"]
def paragraph6 : List String := ["הוי", "להו", "תרי", "לאוי", "וחד", "עשה", "ולא", "אתי", "חד", "עשה", "ועקר", "תרי", "לאוי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev flogged (prohibitions positives : Nat) : Bool := decide (prohibitions > positives)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 0).take 3 = ["יתיב", "רב", "דימי"]) else
  if p = «abaye» then decide ((words.drop 8).take 3 = ["אביי", "וכל", "לאו"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 6 = ["וכל", "לאו", "שניתק", "לעשה", "לא", "לקי"]) ∧
    (flogged 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-dimi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 13 = ["הוי", "להו", "תרי", "לאוי", "וחד", "עשה", "ולא", "אתי", "חד", "עשה", "ועקר", "תרי", "לאוי"]) ∧
    (flogged 2 1 = true ∧ flogged 3 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoProhibitionsOnePositiveSubstitution
