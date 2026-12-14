import VerifiedTalmud.Catalog
/-! 4b:15–16. w is the cost of each of the four walls and total their sum. He pays only for the fourth wall, a quarter of the total. The flags mark that the surrounded owner built the fourth wall and Rabbi Yosei’s view. For the first tanna he pays all only if he built it; for Rabbi Yosei whoever built it. -/
namespace Talmud.SurroundedFieldFourthWall
open Catalog

def paragraph15 : List String := ["איבעית", "אימא", "מקיף", "וניקף", "איכא", "בינייהו", "דת\"ק", "סובר", "טעמא", "דעמד", "ניקף", "דמגלגלין", "עליו", "את", "הכל", "אבל", "עמד", "מקיף", "אינו", "נותן", "לו", "אלא", "דמי", "רביעית"]
def paragraph16 : List String := ["ורבי", "יוסי", "סבר", "ל\"ש", "ניקף", "ול\"ש", "מקיף", "אם", "עמד", "וגדר", "מגלגלין", "עליו", "את", "הכל"]

def words : List String := paragraph15 ++ paragraph16
abbrev sides : Nat := 4
abbrev paysAll (surroundedBuilt yoseView : Bool) : Bool := surroundedBuilt || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 24).take 3 = ["ורבי", "יוסי", "סבר"]) else
  false

theorem textualCase (total w : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 6 = ["אינו", "נותן", "לו", "אלא", "דמי", "רביעית"]) ∧
    (total = w * sides → total / sides = w) := by
  refine ⟨by decide, ?_⟩
  unfold sides
  omega

theorem consequence (y : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 31).take 7 = ["אם", "עמד", "וגדר", "מגלגלין", "עליו", "את", "הכל"]) ∧
    (paysAll true y = true ∧ paysAll false false = false ∧ paysAll false true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SurroundedFieldFourthWall
