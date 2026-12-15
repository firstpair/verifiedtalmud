import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17b:3. The transmission formula separates Hiyya bar Ami from Ulla before the case is introduced. The report moves from darkness on the road through the transfer to a gentile to the closing date formula. -/
namespace Talmud.ThePurseDecreeInTransmission
open Catalog

def words : List String := ["ואידך", "אמר", "ר'", "חייא", "בר", "אמי", "משמיה", "דעולא", "אף", "מי", "שהחשיך", "לו", "בדרך", "נותן", "כיסו", "לנכרי", "בו", "ביום", "גזרו:"]

abbrev precedes65 (x y : String) := words.idxOf x < words.idxOf y ∧ words.idxOf y < words.length

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-ami» then decide ((words.drop 3).take 3 = ["חייא", "בר", "אמי"]) else
  if p = «ulla» then decide ((words.drop 7).take 1 = ["דעולא"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 1).take 7 = ["אמר", "ר'", "חייא", "בר", "אמי", "משמיה", "דעולא"]) ∧
    (precedes65 "חייא" "משמיה" ∧ precedes65 "משמיה" "דעולא" ∧ precedes65 "דעולא" "אף") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-hiyya-b-ami» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 9).take 10 = ["מי", "שהחשיך", "לו", "בדרך", "נותן", "כיסו", "לנכרי", "בו", "ביום", "גזרו:"]) ∧
    (precedes65 "שהחשיך" "בדרך" ∧ precedes65 "בדרך" "כיסו" ∧ precedes65 "כיסו" "לנכרי" ∧ precedes65 "לנכרי" "ביום" ∧ words.getLast? = some "גזרו:") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePurseDecreeInTransmission
