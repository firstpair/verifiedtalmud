import VerifiedTalmud.Catalog
/-! 128a:2–3. The first flag marks the reversed attribution in Tevul Yom, the second that the larger piece rises with the smaller. With the reversal Rabbi Meir counts it one item even if it does not rise. The flags mark the impurity of one who immersed that day and an attached piece. Perhaps Rabbi Meir (ר"מ) treats that lighter impurity leniently: it does not pass to the whole item. -/
namespace Talmud.ReversedAttributionInTevulYom
open Catalog

def paragraph2 : List String := ["ואמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]
def paragraph3 : List String := ["ומאי", "קושיא", "דילמא", "שני", "ליה", "לר\"מ", "בין", "טבול", "יום", "לשאר", "טומאות"]

def words : List String := paragraph2 ++ paragraph3
abbrev onePiece (reversed liftsTogether : Bool) : Bool := reversed || liftsTogether
abbrev impartsToAll (tevulYom attached : Bool) : Bool := attached && !tevulYom

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["ואמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]) ∧
    (onePiece true l = true ∧ onePiece false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 9 = ["דילמא", "שני", "ליה", "לר\"מ", "בין", "טבול", "יום", "לשאר", "טומאות"]) ∧
    (impartsToAll true a = false ∧ impartsToAll false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReversedAttributionInTevulYom
