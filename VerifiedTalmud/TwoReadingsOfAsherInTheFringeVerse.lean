import VerifiedTalmud.Catalog
/-! 18b:12. The first response identifies asher with its prefixed preposition as the basis for including the garment of a blind person. The second answer repeats the underlying word but explicitly declines that derivation. The difference concerns textual method. -/
namespace Talmud.TwoReadingsOfAsherInTheFringeVerse
open Catalog

def words : List String := ["[ואידך", "נפקא", "ליה", "מאשר", "ואידך", "אשר", "לא", "דריש]:"]

abbrev first345 := words.take 4
abbrev second345 := words.drop 4

theorem textualCase  :
    ((words.drop 0).take 4 = ["[ואידך", "נפקא", "ליה", "מאשר"]) ∧
    (first345.getLast? = some "מאשר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ואידך", "אשר", "לא", "דריש]:"]) ∧
    (second345 = ["ואידך","אשר","לא","דריש]:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfAsherInTheFringeVerse
