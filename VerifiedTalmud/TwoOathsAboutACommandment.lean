import VerifiedTalmud.Catalog
/-! 27a:1. Restrict to an existing commandment and the offering for an oath on an utterance. True denotes an oath to perform it. Apply the dissent to the undertaking to fulfill the commandment. Do not assign a numbered namesake. -/
namespace Talmud.TwoOathsAboutACommandment
open Catalog

def words : List String := ["מתני׳", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "פטור", "לקיים", "ולא", "קיים", "פטור", "שהיה", "בדין", "שיהא", "חייב", "כדברי", "ר'", "יהודה", "בן", "בתירא"]

abbrev obligation (perform minority : Bool) := perform && minority

theorem textualCase (p : Bool) :
    ((words.drop 1).take 7 = ["נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "פטור"] ∧
     (words.drop 8).take 4 = ["לקיים", "ולא", "קיים", "פטור"]) ∧
    (obligation p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 12).take 9 = ["שהיה", "בדין", "שיהא", "חייב", "כדברי", "ר'", "יהודה", "בן", "בתירא"]) ∧
    (obligation p true ≠ obligation p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoOathsAboutACommandment
