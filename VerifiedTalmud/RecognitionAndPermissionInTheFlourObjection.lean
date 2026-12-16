import VerifiedTalmud.Catalog
/-! 46b:7. The objection suggests recognizing the designation while requiring a separate correction from elsewhere. It does not settle the flour case. For the perforated and unperforated containers the cited correction involves both teruma and tithe. Omission of either fails the test. -/
namespace Talmud.RecognitionAndPermissionInTheFlourObjection
open Catalog

def words : List String := ["ותיהוי", "תרומה", "ולא", "תאכל", "עד", "שיוציא", "עליה", "חלה", "ממקום", "אחר", "מי", "לא", "תנן", "מן", "הנקוב", "על", "שאינו", "נקוב", "תרומה", "ולא", "תאכל", "עד", "שיוציא", "עליה", "תרומה", "ומעשר", "ממקום", "אחר"]

abbrev edible126 (recognized corrected : Bool) := recognized && corrected

theorem textualCase  :
    ((words.drop 0).take 10 = ["ותיהוי", "תרומה", "ולא", "תאכל", "עד", "שיוציא", "עליה", "חלה", "ממקום", "אחר"]) ∧
    (edible126 true false = false ∧ edible126 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t m : Bool) :
    ((words.drop 13).take 5 = ["מן", "הנקוב", "על", "שאינו", "נקוב"] ∧
     (words.drop 18).take 10 = ["תרומה", "ולא", "תאכל", "עד", "שיוציא", "עליה", "תרומה", "ומעשר", "ממקום", "אחר"]) ∧
    (edible126 true (t && m) = true ↔ t = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.RecognitionAndPermissionInTheFlourObjection
