import VerifiedTalmud.Catalog
/-! 93a:1. The flag says whether he could act via an agent. Likewise. -/
namespace Talmud.DistantJourneyWithAgent
open Catalog

def words : List String := ["מה", "טמא", "שספק", "בידו", "לעשות", "ואינו", "עושה", "אף", "דרך", "רחוקה", "נמי", "שספק", "בידו", "לעשות", "ואינו", "עושה"]

abbrev exempt3443 (couldViaAgent : Bool) : Bool := couldViaAgent

theorem textualCase  :
    ((words.drop 0).take 7 = ["מה", "טמא", "שספק", "בידו", "לעשות", "ואינו", "עושה"]) ∧
    (exempt3443 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 9 = ["אף", "דרך", "רחוקה", "נמי", "שספק", "בידו", "לעשות", "ואינו", "עושה"]) ∧
    (exempt3443 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistantJourneyWithAgent
