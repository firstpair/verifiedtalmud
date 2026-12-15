import VerifiedTalmud.Catalog
/-! 53b:16. The chain lists the reporter first and the one who raised the dilemma second. Rav Pappi reports; Rav Bivi bar Abaye raises it. Every member of the chain is one of the two Amoraim, and the last is Rav Bivi bar Abaye. -/
namespace Talmud.RavPappiReportsRavBiviDilemma
open Catalog

def words : List String := ["אמר", "רב", "פפי", "בעי", "רב", "ביבי", "בר", "אביי"]

def chain : List Person := [«rav-pappi», «rav-bivi-b-abaye»]

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 1).take 2 = ["רב", "פפי"]) else
  if p = «rav-bivi-b-abaye» then decide ((words.drop 5).take 3 = ["ביבי", "בר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "פפי"]) ∧
    (chain.head? = some «rav-pappi» ∧ chain.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-bivi-b-abaye» = true ∧
     (words.drop 3).take 5 = ["בעי", "רב", "ביבי", "בר", "אביי"]) ∧
    (chain.getLast? = some «rav-bivi-b-abaye» ∧ ∀ p ∈ chain, p = «rav-pappi» ∨ p = «rav-bivi-b-abaye») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavPappiReportsRavBiviDilemma
