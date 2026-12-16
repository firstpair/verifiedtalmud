import VerifiedTalmud.Catalog
/-! 49a:17. Rav Kahana’s interlocutors invoke the destination. Hold that fact fixed and vary compulsion. The passage does not supply a numbered identity for Kahana. On the supplied reading the journey was forced. A place of Torah and a departure outside the ordinary voluntary pattern are compatible. -/
namespace Talmud.DestinationAndCompulsionInKahanasExile
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "אי", "לא", "נסיבנא", "כהנתא", "לא", "גלאי", "אמרו", "ליה", "והא", "למקום", "תורה", "גלית", "לא", "גלאי", "כדגלי", "אינשי"]

abbrev ordinary116 (learning forced : Bool) := (learning,!forced)

theorem textualCase (f : Bool) :
    ((words.drop 0).take 9 = ["אמר", "רב", "כהנא", "אי", "לא", "נסיבנא", "כהנתא", "לא", "גלאי"] ∧
     (words.drop 11).take 4 = ["והא", "למקום", "תורה", "גלית"]) ∧
    ((ordinary116 true f).1 = true ∧ (ordinary116 true f).2 ≠ (ordinary116 true (!f)).2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 15).take 4 = ["לא", "גלאי", "כדגלי", "אינשי"]) ∧
    (ordinary116 true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DestinationAndCompulsionInKahanasExile
