import VerifiedTalmud.Catalog
/-! 153a:9. Read the two words following the adjective in the alternative exposition. The same introductory word appears twice with different glosses in verse order. -/
namespace Talmud.GarmentsAndOilInTheAlternateReading
open Catalog

def words : List String := ["ד\"א", "בכל", "עת", "יהיו", "בגדיך", "לבנים", "אלו", "ציצית", "ושמן", "על", "ראשך", "אל", "יחסר", "אלו", "תפילין:"]

abbrev gloss65 (n : Nat) := (words.drop n).take 2

theorem textualCase  :
    ((words.drop 4).take 4 = ["בגדיך", "לבנים", "אלו", "ציצית"]) ∧
    (gloss65 (words.idxOf "לבנים" + 1) = ["אלו","ציצית"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["ושמן", "על", "ראשך", "אל", "יחסר", "אלו", "תפילין:"]) ∧
    (words.count "אלו" = 2 ∧ gloss65 (words.idxOf "יחסר" + 1) = ["אלו","תפילין:"] ∧ words.idxOf "ציצית" < words.idxOf "ושמן") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentsAndOilInTheAlternateReading
