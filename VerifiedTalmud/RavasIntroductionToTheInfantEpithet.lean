import VerifiedTalmud.Catalog
/-! 9a:15. The first-person phrase records someone telling Rava this matter. Follow the aligned translation of the last word as infant. The epithet continues on 9b, which explains it through Rav Ahadvoi bar Ami. -/
namespace Talmud.RavasIntroductionToTheInfantEpithet
open Catalog

def words : List String := ["אמר", "רבא", "האי", "מילתא", "אישתעי", "לי", "עולא"]

abbrev reporter := «rava»
abbrev transmission := (words.drop 4).take 2
abbrev finalWord := words.drop 6

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבא", "האי", "מילתא", "אישתעי", "לי"]) ∧
    (reporter = «rava» ∧ transmission = ["אישתעי","לי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["אישתעי", "לי", "עולא"]) ∧
    (finalWord = ["עולא"] ∧ words.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavasIntroductionToTheInfantEpithet
