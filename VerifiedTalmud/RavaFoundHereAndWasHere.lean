import VerifiedTalmud.Catalog
/-! 75b:6–7. In both clauses where the blemishes were found is where they were: found in her father’s house, they were there. The first flag is that they were found in her father’s house; the second that they were there at that time. Once she entered the husband’s domain, he must prove the blemishes were there before betrothal, not merely before marriage. The first flag is that she is in the husband’s domain; the second that the proof is of blemishes before betrothal. -/
namespace Talmud.RavaFoundHereAndWasHere
open Catalog

def paragraph6 : List String := ["רבא", "אמר", "רישא", "כאן", "נמצאו", "וכאן", "היו", "סיפא", "נמי", "כאן", "נמצאו", "וכאן", "היו"]
def paragraph7 : List String := ["איתיביה", "אביי", "נכנסה", "לרשות", "הבעל", "הבעל", "צריך", "להביא", "ראיה", "שעד", "שלא", "תתארס", "היו", "בה", "מומין", "אלו", "והיה", "מקחו", "מקח", "טעות", "עד", "שלא", "תתארס", "אין", "משתתארס", "לא", "ואמאי", "לימא", "כאן", "נמצאו", "וכאן", "היו"]

def words : List String := paragraph6 ++ paragraph7
abbrev mistakenSale (foundAtFather defectsThere : Bool) : Bool := foundAtFather && defectsThere
abbrev proofBeforeBetrothal (inHusbandDomain beforeBetrothal : Bool) : Bool := !inHusbandDomain || beforeBetrothal

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["רישא", "כאן", "נמצאו", "וכאן", "היו"]) ∧
    (mistakenSale true true = true ∧ mistakenSale f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 18).take 11 = ["הבעל", "צריך", "להביא", "ראיה", "שעד", "שלא", "תתארס", "היו", "בה", "מומין", "אלו"]) ∧
    (proofBeforeBetrothal true true = true ∧ proofBeforeBetrothal true false = false ∧ proofBeforeBetrothal false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RavaFoundHereAndWasHere
