import VerifiedTalmud.Catalog
/-! 127b:20–21. The flags mark holding the small piece and the large one rising with it. Even if the large one does not rise, it counts as one with the small one. The flags mark food sliced and still partly attached. The mishna of Tevul Yom about such food is set against Rabbi Meir’s statement. -/
namespace Talmud.RabbiMeirHoldingTheSmallPiece
open Catalog

def paragraph20 : List String := ["דרבי", "יוחנן", "רמי", "דר\"מ", "אדר\"מ", "מי", "אמר", "ר'", "מאיר", "אוחז", "בקטן", "ואין", "גדול", "עולה", "עמו", "הרי", "הוא", "כמוהו"]
def paragraph21 : List String := ["ורמינהו", "אוכל", "שנפרס", "ומעורה", "במקצת"]

def words : List String := paragraph20 ++ paragraph21
abbrev countsAsOne (holdsSmall largeRises : Bool) : Bool := holdsSmall
abbrev partlyAttached (sliced attached : Bool) : Bool := sliced && attached

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["דרבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 9 = ["אוחז", "בקטן", "ואין", "גדול", "עולה", "עמו", "הרי", "הוא", "כמוהו"]) ∧
    (countsAsOne true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 4 = ["אוכל", "שנפרס", "ומעורה", "במקצת"]) ∧
    (partlyAttached s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.RabbiMeirHoldingTheSmallPiece
