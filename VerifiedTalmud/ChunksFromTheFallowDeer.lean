import VerifiedTalmud.Catalog
/-! 7b:11. The flags mark egg cells and seed of a ram. They thought them egg cells and forbidden. Same flags. They are the seed of a ram, which the deer discharges, so they are not forbidden as eggs. -/
namespace Talmud.ChunksFromTheFallowDeer
open Catalog

def words : List String := ["חלי", "דיחמורתא", "סבור", "רבנן", "למימר", "ביעי", "נינהו", "ואסירן", "אמר", "רב", "ספרא", "זרעא", "דאילא", "הוא", "דאזיל", "בתר", "אילתא", "ואיידי", "דרחמה", "צר", "לא", "מזדקקא", "ואזיל", "בתר", "יחמורתא", "ונתרי"]

abbrev forbiddenChunk (eggCells fromRam : Bool) : Bool := eggCells && !fromRam

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 10).take 1 = ["ספרא"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     (words.drop 2).take 6 = ["סבור", "רבנן", "למימר", "ביעי", "נינהו", "ואסירן"]) ∧
    (forbiddenChunk true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 11).take 3 = ["זרעא", "דאילא", "הוא"]) ∧
    (forbiddenChunk e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ChunksFromTheFallowDeer
