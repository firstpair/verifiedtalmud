import VerifiedTalmud.Catalog
/-! 70b:10–11. Species 0 to 4 are the five grains, 5 rice, 6 millet; analogy words are 0 bread and 1 first. Reish Lakish learns bread from bread in the matza verse, so only the five grains are forbidden before the omer. Laws are 0 eating new crop, 1 reaping. Rabbi Yoḥanan learns first from first in the ḥalla verse. -/
namespace Talmud.NewCropAndReapingBeforeTheOmer
open Catalog

def paragraph10 : List String := ["ואסורין", "בחדש", "מלפני", "הפסח:", "מנא", "הני", "מילי", "אמר", "ריש", "לקיש", "אתיא", "לחם", "לחם", "ממצה:"]
def paragraph11 : List String := ["ולקצור", "לפני", "העומר:", "מנא", "הני", "מילי", "אמר", "רבי", "יוחנן", "אתיא", "ראשית", "ראשית", "מחלה"]

def words : List String := paragraph10 ++ paragraph11
abbrev fiveGrains (species : Nat) : Bool := decide (species < 5)
abbrev analogyWord (law : Nat) : Nat := if law == 0 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 7).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 6 = ["אמר", "ריש", "לקיש", "אתיא", "לחם", "לחם"]) ∧
    (fiveGrains 4 = true ∧ fiveGrains 5 = false ∧ analogyWord 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 4 = ["אתיא", "ראשית", "ראשית", "מחלה"]) ∧
    (analogyWord 1 = 1 ∧ fiveGrains 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NewCropAndReapingBeforeTheOmer
