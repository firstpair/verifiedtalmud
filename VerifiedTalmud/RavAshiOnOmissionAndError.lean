import VerifiedTalmud.Catalog
/-! 26a:21. Count the words from zero. Distinguish the cited baraita’s wording from the suggested alternative. Check the contrast marker directly. Both words appear in the discussion but only one is affirmed. -/
namespace Talmud.RavAshiOnOmissionAndError
open Catalog

def words : List String := ["אמר", "רב", "אשי", "דיקא", "נמי", "דקתני", "בטל", "ולא", "קתני", "טעה", "ש\"מ:"]

abbrev stated := words[6]!
abbrev contrast := words[9]!

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 5 = ["דקתני", "בטל", "ולא", "קתני", "טעה"]) ∧
    (stated = "בטל" ∧ contrast = "טעה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["ולא", "קתני", "טעה", "ש\"מ:"]) ∧
    (contrast ∈ words ∧ contrast ≠ stated ∧ (words.drop 7).take 2 = ["ולא","קתני"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAshiOnOmissionAndError
