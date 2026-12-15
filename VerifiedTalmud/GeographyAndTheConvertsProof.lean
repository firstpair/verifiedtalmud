import VerifiedTalmud.Catalog
/-! 47a:1. True denotes the Land of Israel. The variable concerns the evidence required from the claimant. Both require evidence in the Land. The Sages extend the requirement abroad. -/
namespace Talmud.GeographyAndTheConvertsProof
open Catalog

def words : List String := ["אין", "לי", "אלא", "בארץ", "בח\"ל", "מנין", "תלמוד", "לומר", "אתך", "בכל", "מקום", "שאתך", "אם", "כן", "מה", "ת\"ל", "בארץ", "בארץ", "צריך", "להביא", "ראיה", "בח\"ל", "אין", "צריך", "להביא", "ראיה", "דברי", "ר'", "יהודה", "וחכמים", "אומרים", "בין", "בארץ", "בין", "בחוצה", "לארץ", "צריך", "להביא", "ראיה"]

abbrev evidence (sages land : Bool) := sages || land

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 3 = ["דברי", "ר'", "יהודה"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 9 = ["בארץ", "צריך", "להביא", "ראיה", "בח\"ל", "אין", "צריך", "להביא", "ראיה"]) ∧
    (evidence false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 10 = ["וחכמים", "אומרים", "בין", "בארץ", "בין", "בחוצה", "לארץ", "צריך", "להביא", "ראיה"]) ∧
    ((evidence true l ≠ evidence false l) ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GeographyAndTheConvertsProof
