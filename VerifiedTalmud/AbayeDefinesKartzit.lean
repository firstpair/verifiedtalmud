import VerifiedTalmud.Catalog
/-! 86b:15. The first two words ask about kartzit. The answer begins after the attribution to Abaye. The edition renders the final two words as between the sheaves. The full answer combines the kind of insect and its location. -/
namespace Talmud.AbayeDefinesKartzit
open Catalog

def words : List String := ["מאי", "קרצית", "אמר", "אביי", "דידבתא", "דביני", "כיפי"]

abbrev gloss := words.drop 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["מאי", "קרצית", "אמר", "אביי"]) ∧
    (words.take 2 = ["מאי","קרצית"] ∧ gloss.head? = some "דידבתא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 3 = ["דידבתא", "דביני", "כיפי"]) ∧
    (gloss = ["דידבתא","דביני","כיפי"] ∧ gloss.drop 1 = ["דביני","כיפי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeDefinesKartzit
