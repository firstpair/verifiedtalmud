import VerifiedTalmud.Catalog
/-! 8b:7. Separate Rav Ashi’s name and verb from the expression introducing an example. Measure what remains after the introductory expression without inferring the disputed circumstance. -/
namespace Talmud.RavAshiIntroducesACaseInSanhedrin
open Catalog

def words : List String := ["רב", "אשי", "אמר", "כגון"]

abbrev attribution := words.take 3
abbrev caseOpening := words.drop 3

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["רב", "אשי", "אמר", "כגון"]) ∧
    (attribution = ["רב","אשי","אמר"] ∧ caseOpening.head? = some "כגון") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 1 = ["כגון"]) ∧
    (caseOpening.tail = [] ∧ caseOpening.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAshiIntroducesACaseInSanhedrin
