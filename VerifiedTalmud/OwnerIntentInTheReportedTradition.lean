import VerifiedTalmud.Catalog
/-! 38b:9. Retain the full attested patronymic. The passage does not specify HaGelili or identify this speaker with the earlier disputant. Assume the other conditions for piggul and vary only whose improper intent is present. -/
namespace Talmud.OwnerIntentInTheReportedTradition
open Catalog

def words : List String := ["גמ׳", "הני", "תנאי", "אית", "להו", "דר'", "אליעזר", "ברבי", "יוסי", "דתניא", "אמר", "ר'", "אליעזר", "ברבי", "יוסי", "שמעתי", "שהבעלים", "מפגלין"]

abbrev reported := (words.drop 11).take 4
abbrev invalid (owner priest : Bool) := owner || priest

theorem textualCase  :
    ((words.drop 5).take 4 = ["דר'", "אליעזר", "ברבי", "יוסי"] ∧
     (words.drop 10).take 5 = ["אמר", "ר'", "אליעזר", "ברבי", "יוסי"]) ∧
    (reported = ["ר'","אליעזר","ברבי","יוסי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o p : Bool) :
    ((words.drop 15).take 3 = ["שמעתי", "שהבעלים", "מפגלין"]) ∧
    (invalid o p ≠ p ↔ o = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

end Talmud.OwnerIntentInTheReportedTradition
