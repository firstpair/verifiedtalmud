import VerifiedTalmud.Catalog
/-! 31a:16. Read the word following each occurrence of Bei. The endpoints are alternative versions of the journey. Locate the alternative report marker between the destinations, after the common departure. -/
namespace Talmud.MordekhaiEscortVariants
open Catalog

def words : List String := ["רב", "מרדכי", "אלוייה", "לרב", "שימי", "בר", "אשי", "מהגרוניא", "ועד", "בי", "כיפי", "ואמרי", "לה", "עד", "בי", "דורא:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def destinations := (List.range words.length).filter fun i => letters (words.getD i "") == letters "בי"

def inPassage (p : Person) : Bool :=
  if p = «rav-mordekhai» then decide ((words.drop 1).take 1 = ["מרדכי"]) else
  if p = «rav-shimi-b-ashi» then decide ((words.drop 4).take 1 = ["שימי"]) else
  false

theorem textualCase  :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 0).take 7 = ["רב", "מרדכי", "אלוייה", "לרב", "שימי", "בר", "אשי"] ∧
     (words.drop 8).take 8 = ["ועד", "בי", "כיפי", "ואמרי", "לה", "עד", "בי", "דורא:"]) ∧
    (destinations.map (fun i => letters (words.getD (i+1) "")) = ["כיפי","דורא"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mordekhai» = true ∧
     inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 7).take 4 = ["מהגרוניא", "ועד", "בי", "כיפי"]) ∧
    (7 < destinations.headD 0 ∧ destinations.headD 0 < 11 ∧ 11 < destinations.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MordekhaiEscortVariants
