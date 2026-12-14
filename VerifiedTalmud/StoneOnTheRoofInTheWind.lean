import VerifiedTalmud.Catalog
/-! 29a:2. The flags mark a usual wind, the disputed middle case, and Rabbi Meir’s view. A stone, knife or load left on the roof that fell in a usual wind and caused damage: he is liable. Jugs put on the roof to dry that fell in an unusual wind: he is exempt. -/
namespace Talmud.StoneOnTheRoofInTheWind
open Catalog

def words : List String := ["ומודים", "חכמים", "לר\"מ", "באבנו", "סכינו", "ומשאו", "שהניחן", "בראש", "גגו", "ונפלו", "ברוח", "מצויה", "והזיקו", "שהוא", "חייב", "ומודה", "ר\"מ", "לרבנן", "במעלה", "קנקנין", "על", "הגג", "ע\"מ", "לנגבן", "ונפלו", "ברוח", "שאינה", "מצויה", "והזיקו", "שהוא", "פטור"]

abbrev liable (usualWind inDispute meirView : Bool) : Bool := if inDispute then meirView else usualWind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 15).take 2 = ["ומודה", "ר\"מ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 6 = ["באבנו", "סכינו", "ומשאו", "שהניחן", "בראש", "גגו"]) ∧
    (liable true false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 7 = ["ונפלו", "ברוח", "שאינה", "מצויה", "והזיקו", "שהוא", "פטור"]) ∧
    (liable false false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.StoneOnTheRoofInTheWind
