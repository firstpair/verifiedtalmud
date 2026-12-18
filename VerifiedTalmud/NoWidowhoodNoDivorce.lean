import VerifiedTalmud.Catalog
/-! 69a:1. The flag says whether he could marry her. A gentile and a slave. -/
namespace Talmud.NoWidowhoodNoDivorce
open Catalog

def words : List String := ["מי", "שיש", "לו", "אלמנות", "וגירושין", "בה", "יצאו", "עובד", "כוכבים", "ועבד", "שאין", "לו", "אלמנות", "וגירושין"]

abbrev disqualifiesByIntercourse2850 (canMarry : Bool) : Bool := !canMarry

theorem textualCase  :
    ((words.drop 0).take 6 = ["מי", "שיש", "לו", "אלמנות", "וגירושין", "בה"]) ∧
    (disqualifiesByIntercourse2850 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 8 = ["יצאו", "עובד", "כוכבים", "ועבד", "שאין", "לו", "אלמנות", "וגירושין"]) ∧
    (disqualifiesByIntercourse2850 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoWidowhoodNoDivorce
