import VerifiedTalmud.Catalog
/-! 65a:16. Among other things, a cap. The first flag says she is supported through a trustee, the second that the cap is in the mishna’s list. Rav Pappa, to Abaye. The first flag says the clause is cited, the second that Rav Pappa asks; the question follows in the next paragraph, outside the cited range. -/
namespace Talmud.PappaAsksAboutTheCap
open Catalog

def words : List String := ["ונותן", "לה", "כפה:", "אמר", "ליה", "רב", "פפא", "לאביי"]

abbrev owesCap (supportedByTrustee capListed : Bool) : Bool := supportedByTrustee && capListed
abbrev questionRaised (clauseCited pappaAsks : Bool) : Bool := clauseCited && pappaAsks

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 7).take 1 = ["לאביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["ונותן", "לה", "כפה:"]) ∧
    (owesCap true true = true ∧ owesCap s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["אמר", "ליה", "רב", "פפא", "לאביי"]) ∧
    (questionRaised true true = true ∧ questionRaised c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PappaAsksAboutTheCap
