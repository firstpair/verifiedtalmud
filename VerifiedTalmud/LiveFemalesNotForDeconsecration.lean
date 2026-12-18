import VerifiedTalmud.Catalog
/-! 41a:1. The flag says whether slaughtered. No, lest he raise flocks. -/
namespace Talmud.LiveFemalesNotForDeconsecration
open Catalog

def words : List String := ["בזכרים", "אבל", "בנקבות", "דברי", "הכל", "על", "שחוטין", "מתחללין", "על", "חיין", "אין", "מתחללין", "גזרה", "שמא", "יגדל", "מהן", "עדרים"]

abbrev deconsecrates3302 (slaughtered : Bool) : Bool := slaughtered

theorem textualCase  :
    ((words.drop 1).take 7 = ["אבל", "בנקבות", "דברי", "הכל", "על", "שחוטין", "מתחללין"]) ∧
    (deconsecrates3302 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 9 = ["על", "חיין", "אין", "מתחללין", "גזרה", "שמא", "יגדל", "מהן", "עדרים"]) ∧
    (deconsecrates3302 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiveFemalesNotForDeconsecration
