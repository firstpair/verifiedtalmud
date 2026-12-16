import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 6b:28. The four words after the reporting abbreviation identify Rav Ika son of Rav Ami. The remaining clause announces consistency with earlier positions. The transition contains two words about the positions followed by the introduction to the teaching. Its substance follows on the next page. -/
namespace Talmud.IkaIntroducesTheParallelPositions
open Catalog

def words : List String := ["א\"ר", "איקא", "בריה", "דרב", "אמי", "ואזדו", "לטעמייהו", "דתניא"]

abbrev speaker114 := (words.drop 1).take 4
abbrev transition114 := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rav-ika-b-rav-ami» then decide ((words.drop 1).take 4 = ["איקא", "בריה", "דרב", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "איקא", "בריה", "דרב", "אמי"] ∧
     (words.drop 5).take 2 = ["ואזדו", "לטעמייהו"]) ∧
    (words.take 1 ++ speaker114 ++ transition114 = words ∧ speaker114.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ika-b-rav-ami» = true ∧
     (words.drop 5).take 3 = ["ואזדו", "לטעמייהו", "דתניא"]) ∧
    (transition114.length = 3 ∧ transition114.drop 2 = [words.getLast!]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IkaIntroducesTheParallelPositions
