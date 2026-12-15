import VerifiedTalmud.Catalog
/-! 30b:7–9. Record accepted commitments for hands and general purity in that order. Long means twelve months and short means thirty days. Use the corrected report for Hillel. -/
namespace Talmud.HandsBeforePurityAndProbation
open Catalog

def paragraph7 : List String := ["ת\"ר", "מקבלין", "לכנפים", "ואח\"כ", "מקבלין", "לטהרות", "ואם", "אמר", "איני", "מקבל", "אלא", "לכנפים", "מקבלין", "אותו", "קיבל", "לטהרות", "ולא", "קיבל", "לכנפים", "אף", "לטהרות", "לא", "קיבל:"]
def paragraph8 : List String := ["ת\"ר", "עד", "כמה", "מקבלין", "אותו", "בית", "שמאי", "אומרים", "למשקין", "שלשים", "יום", "לכסות", "שנים", "עשר", "חודש", "ובית", "הלל", "אומרים", "אחד", "זה", "ואחד", "זה", "לשנים", "עשר", "חודש"]
def paragraph9 : List String := ["אם", "כן", "הוה", "ליה", "מקולי", "בית", "שמאי", "ומחומרי", "בית", "הלל", "אלא", "בית", "הלל", "אומרים", "אחד", "זה", "ואחד", "זה", "לשלשים:"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev accepted (hands purity : Bool) := (hands, hands && purity)
abbrev longTrial (shammai garments : Bool) := shammai && garments

theorem textualCase (p : Bool) :
    ((words.drop 8).take 6 = ["איני", "מקבל", "אלא", "לכנפים", "מקבלין", "אותו"] ∧
     (words.drop 19).take 4 = ["אף", "לטהרות", "לא", "קיבל:"]) ∧
    (accepted false p = (false,false) ∧ accepted true p = (true,p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    ((words.drop 31).take 7 = ["למשקין", "שלשים", "יום", "לכסות", "שנים", "עשר", "חודש"] ∧
     (words.drop 58).take 9 = ["אלא", "בית", "הלל", "אומרים", "אחד", "זה", "ואחד", "זה", "לשלשים:"]) ∧
    (longTrial true g ≠ longTrial false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.HandsBeforePurityAndProbation
