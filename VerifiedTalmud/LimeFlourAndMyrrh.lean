import VerifiedTalmud.Catalog
/-! 43a:1. By rank. Oil of myrrh. -/
namespace Talmud.LimeFlourAndMyrrh
open Catalog

def words : List String := ["שהגיעו", "לפרקן", "ולא", "הגיעו", "לשנים", "בנות", "עניים", "טופלות", "אותן", "בסיד", "בנות", "עשירים", "טופלות", "אותן", "בסולת", "בנות", "מלכים", "בשמן", "המור", "שנא'", "(אסתר", "ב,", "יב)", "ששה", "חדשים", "בשמן", "המור"]

abbrev smear3030 (rank : String) : String := if rank == "poor" then "lime" else if rank == "wealthy" then "flour" else "myrrh oil"

theorem textualCase  :
    ((words.drop 5).take 10 = ["בנות", "עניים", "טופלות", "אותן", "בסיד", "בנות", "עשירים", "טופלות", "אותן", "בסולת"]) ∧
    (smear3030 "poor" = "lime") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["בנות", "מלכים", "בשמן", "המור"]) ∧
    (smear3030 "kings" = "myrrh oil") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimeFlourAndMyrrh
