import VerifiedTalmud.Catalog
/-! 34a:11. Without the exclusion the shared date would transfer the obligation from matza to the sukka. It blocks the proposed transfer even when one accepts the verbal analogy. The continuation is 34b:1. -/
namespace Talmud.SukkahFifteenthAnalogy
open Catalog

def words : List String := ["ורבא", "אמר"]

def context34bp1 : List String := ["איצטריך", "סד\"א", "נילף", "חמשה", "עשר", "חמשה", "עשר", "מחג", "המצות", "מה", "להלן", "נשים", "חייבות", "אף", "כאן", "נשים", "חייבות", "צריכא"]
def wouldTransfer (analogy exclusion : Bool) : Bool := analogy && !exclusion

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ורבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["ורבא", "אמר"]) ∧
    ((context34bp1.drop 2).take 16 = ["נילף", "חמשה", "עשר", "חמשה", "עשר", "מחג", "המצות", "מה", "להלן", "נשים", "חייבות", "אף", "כאן", "נשים", "חייבות", "צריכא"] ∧ (wouldTransfer true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (analogy exclusion : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["ורבא", "אמר"]) ∧
    ((context34bp1.drop 2).take 16 = ["נילף", "חמשה", "עשר", "חמשה", "עשר", "מחג", "המצות", "מה", "להלן", "נשים", "חייבות", "אף", "כאן", "נשים", "חייבות", "צריכא"] ∧ (wouldTransfer analogy exclusion = true ↔ analogy = true ∧ exclusion = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases analogy <;> cases exclusion <;> decide

end Talmud.SukkahFifteenthAnalogy
