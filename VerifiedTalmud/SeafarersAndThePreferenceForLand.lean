import VerifiedTalmud.Catalog
/-! 32a:9. Model reaching land as the earliest point when the seafarer may be settled. Earlier stages fail this necessary condition. At arrival the obstacle invoked against living at sea is removed. This does not assert that every person on land is calm. -/
namespace Talmud.SeafarersAndThePreferenceForLand
open Catalog

def words : List String := ["אמר", "להן", "בימא", "יאי", "למידר", "או", "ביבשתא", "יאי", "למידר", "אמרו", "ליה", "ביבשתא", "יאי", "למידר", "דהא", "כל", "נחותי", "ימא", "לא", "מיתבא", "דעתיהון", "עד", "דסלקין", "ליבשתא"]

abbrev settled133 (arrival now : Nat) := arrival ≤ now

theorem textualCase (a t : Nat) :
    ((words.drop 15).take 6 = ["כל", "נחותי", "ימא", "לא", "מיתבא", "דעתיהון"] ∧
     (words.drop 21).take 3 = ["עד", "דסלקין", "ליבשתא"]) ∧
    (t < a → ¬ settled133 a t) := by
  refine ⟨by decide, ?_⟩
  unfold settled133; omega

theorem consequence (a t : Nat) :
    ((words.drop 11).take 7 = ["ביבשתא", "יאי", "למידר", "דהא", "כל", "נחותי", "ימא"]) ∧
    (t < a → settled133 a a ∧ ¬ settled133 a t) := by
  refine ⟨by decide, ?_⟩
  unfold settled133; omega

end Talmud.SeafarersAndThePreferenceForLand
