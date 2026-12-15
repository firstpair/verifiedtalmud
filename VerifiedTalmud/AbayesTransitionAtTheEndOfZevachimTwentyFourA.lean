import VerifiedTalmud.Catalog
/-! 24a:17. Record the speaker and the two-word transition in the final fragment of the side. Test the paragraph boundary only. The argument about adjoining clauses begins on the next side. -/
namespace Talmud.AbayesTransitionAtTheEndOfZevachimTwentyFourA
open Catalog

def words : List String := ["אלא", "אמר", "אביי"]

abbrev speaker := «abaye»
abbrev lead := words.take 2
abbrev remainderAfterName := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "אביי"]) ∧
    (speaker = «abaye» ∧ lead = ["אלא","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 2 = ["אמר", "אביי"]) ∧
    (words = lead ++ ["אביי"] ∧ remainderAfterName = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesTransitionAtTheEndOfZevachimTwentyFourA
