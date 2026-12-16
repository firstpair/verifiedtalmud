import VerifiedTalmud.Catalog
/-! 116a:11. The three cues introduce the sequence of expositions attributed in the translation to Rabbi Pinehas ben Hama. The term for a poor person occupies the middle position. The mnemonic alone does not attribute a teaching to a person called Hadad. -/
namespace Talmud.HadadPovertyAndTheSage
open Catalog

def words : List String := ["סימן", "הדד", "עני", "וחכם:"]

abbrev cues534 := words.drop 1

theorem textualCase  :
    ((words.drop 0).take 4 = ["סימן", "הדד", "עני", "וחכם:"]) ∧
    (cues534.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["הדד", "עני", "וחכם:"]) ∧
    (cues534[1]? = some "עני" ∧ cues534[0]? ≠ cues534[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HadadPovertyAndTheSage
