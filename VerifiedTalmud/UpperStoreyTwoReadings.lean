import VerifiedTalmud.Catalog
import VerifiedTalmud.RetainingTheUpperStorey
/-! 63b:1. Removing the first twenty-five words of the earlier quotation leaves the complete exchange here. Rav Zevid speaks of projecting beams and Rav Pappa of building an upper floor. The earlier analysis locates both speakers. Translating those offsets into the present paragraph puts the clauses five words after the beginning of each name. -/
namespace Talmud.UpperStoreyTwoReadings
open Catalog

def words : List String := ["למאי", "הלכתא", "רב", "זביד", "אמר", "שאם", "רצה", "להוציא", "בה", "זיזין", "מוציא", "רב", "פפא", "אמר", "שאם", "רצה", "לבנות", "עלייה", "על", "גבה", "בונה"]

def previous := RetainingTheUpperStorey.words.drop 25

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 2).take 2 = ["רב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 11).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 9 = ["רב", "זביד", "אמר", "שאם", "רצה", "להוציא", "בה", "זיזין", "מוציא"] ∧
     (words.drop 11).take 10 = ["רב", "פפא", "אמר", "שאם", "רצה", "לבנות", "עלייה", "על", "גבה", "בונה"]) ∧
    (words = previous ∧ words.length = 21 ∧ words[2]? = some "רב" ∧ words[11]? = some "רב") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 4 = ["להוציא", "בה", "זיזין", "מוציא"] ∧
     (words.drop 16).take 5 = ["לבנות", "עלייה", "על", "גבה", "בונה"]) ∧
    (words = previous ∧ (RetainingTheUpperStorey.witness «rav-zevid»).map (· - 25 + 5) = [7] ∧ (RetainingTheUpperStorey.witness «rav-pappa»).map (· - 25 + 5) = [16]) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rw [RetainingTheUpperStorey.analysis.1,RetainingTheUpperStorey.analysis.2.1]
  decide

end Talmud.UpperStoreyTwoReadings
