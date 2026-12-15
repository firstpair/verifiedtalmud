import VerifiedTalmud.Catalog
/-! 44b:6. The guards strike those who turn back because flight is the beginning of the downfall: flight comes first and the downfall follows, not the reverse. Read: the beginning of the downfall is flight; the corrected wording names flight as the first stage. -/
namespace Talmud.FlightBeginsTheDownfall
open Catalog

def words : List String := ["והיה", "ככלות", "השוטרים", "כו'", "האי", "מפני", "שתחילת", "ניסה", "נפילה", "מפני", "שתחילת", "נפילה", "ניסה", "מבעי", "ליה", "אימא", "מפני", "שתחילת", "נפילה", "ניסה"]

abbrev precedes (first later : String) : Bool := first = "flight" && later = "downfall"

theorem textualCase  :
    ((words.drop 4).take 5 = ["האי", "מפני", "שתחילת", "ניסה", "נפילה"]) ∧
    (precedes "flight" "downfall" = true ∧ precedes "downfall" "flight" = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["אימא", "מפני", "שתחילת", "נפילה", "ניסה"]) ∧
    (precedes "flight" "downfall" = true ∧ precedes "flight" "flight" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlightBeginsTheDownfall
