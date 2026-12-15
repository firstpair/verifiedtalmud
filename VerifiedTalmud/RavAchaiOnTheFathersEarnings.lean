import VerifiedTalmud.Catalog
/-! 47a:4–5. Say that he pays her the wages she loses, or brings her to the canopy at night. The flags mark these two alternatives; the proof stands only if neither applies. A minor needs no verse, since her father may even sell her. The flags mark a daughter whom the father can sell and a young woman (naarah); only for a young woman, whom he cannot sell, is the verse needed. -/
namespace Talmud.RavAchaiOnTheFathersEarnings
open Catalog

def paragraph4 : List String := ["פריך", "רב", "אחאי", "אימא", "דיהיב", "לה", "שכר", "פקעתה", "אי", "נמי", "דמסר", "לה", "בליליא", "אי", "נמי", "דמסר", "לה", "בשבתות", "וימים", "טובים"]
def paragraph5 : List String := ["אלא", "קטנה", "לא", "צריכא", "קרא", "השתא", "זבוני", "מזבין", "לה", "מעשה", "ידיה", "מיבעי", "[אלא]", "כי", "איצטריך", "קרא", "לנערה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev proofHolds (paysWages atNight : Bool) : Bool := !paysWages && !atNight
abbrev needsVerse (canSell isYoungWoman : Bool) : Bool := !canSell && isYoungWoman

def inPassage (p : Person) : Bool :=
  if p = «rav-achai» then decide ((words.drop 0).take 3 = ["פריך", "רב", "אחאי"]) else
  false

theorem textualCase  :
    (inPassage «rav-achai» = true ∧
     (words.drop 0).take 8 = ["פריך", "רב", "אחאי", "אימא", "דיהיב", "לה", "שכר", "פקעתה"]) ∧
    (proofHolds true false = false ∧ proofHolds false true = false ∧ proofHolds false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-achai» = true ∧
     (words.drop 33).take 4 = ["כי", "איצטריך", "קרא", "לנערה:"]) ∧
    (needsVerse true false = false ∧ needsVerse false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAchaiOnTheFathersEarnings
