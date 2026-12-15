import VerifiedTalmud.Catalog
/-! 4a:4–5. Consider the obligation of women to appear. Without the explicit exclusion, borrowing the assembly rule changes the default. Test the proposed transfer of the positive assembly obligation against the explicit wording about appearance. -/
namespace Talmud.AppearanceAndTheAssemblyAnalogy
open Catalog

def paragraph4 : List String := ["אמר", "מר", "זכור", "להוציא", "את", "הנשים", "הא", "למה", "לי", "קרא", "מכדי", "מצות", "עשה", "שהזמן", "גרמא", "הוא", "וכל", "מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"]
def paragraph5 : List String := ["אצטריך", "סלקא", "דעתך", "אמינא", "נילף", "ראייה", "ראייה", "מהקהל", "מה", "להלן", "נשים", "חייבות", "אף", "כאן", "נשים", "חייבות", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev required (analogy exclusion : Bool) := analogy && !exclusion

theorem textualCase (a : Bool) :
    ((words.drop 17).take 6 = ["מצות", "עשה", "שהזמן", "גרמא", "נשים", "פטורות"] ∧
     (words.drop 27).take 4 = ["נילף", "ראייה", "ראייה", "מהקהל"]) ∧
    (required a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 31).take 9 = ["מה", "להלן", "נשים", "חייבות", "אף", "כאן", "נשים", "חייבות", "קמ\"ל"]) ∧
    (required a false ≠ required a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AppearanceAndTheAssemblyAnalogy
