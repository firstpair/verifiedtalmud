import VerifiedTalmud.Catalog
/-! 17b:13–14. Each digger distances three handbreadths and plasters with lime, so two diggers leave six. The first flag says both came to dig at once, the second that a pit already exists. Without either he may dig beside the boundary. -/
namespace Talmud.ThreeHandbreadthsEachInSoftRock
open Catalog

def paragraph13 : List String := ["אמר", "לך", "אביי", "מתניתין", "שבאו", "לחפור", "בבת", "אחת"]
def paragraph14 : List String := ["תא", "שמע", "סלע", "הבא", "בידים", "זה", "חופר", "בורו", "מכאן", "וזה", "חופר", "בורו", "מכאן", "זה", "מרחיק", "שלשה", "טפחים", "וסד", "בסיד", "וזה", "מרחיק", "שלשה", "טפחים", "וסד", "בסיד", "בא", "בידים", "שאני"]

def words : List String := paragraph13 ++ paragraph14
abbrev gap (diggers : Nat) : Nat := 3 * diggers
abbrev mustDistance (atOnce pitThere : Bool) : Bool := atOnce || pitThere

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 21).take 6 = ["זה", "מרחיק", "שלשה", "טפחים", "וסד", "בסיד"]) ∧
    (gap 2 = 6 ∧ gap 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["אמר", "לך", "אביי", "מתניתין", "שבאו", "לחפור", "בבת", "אחת"]) ∧
    (mustDistance a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeHandbreadthsEachInSoftRock
