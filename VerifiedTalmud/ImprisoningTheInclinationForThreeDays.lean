import VerifiedTalmud.Catalog
/-! 64a:8–9. They imprisoned it for three days, and no fresh egg could be found in all the land. Heaven does not grant halves, so a prayer for half would fail; instead they blinded it. The first flag marks a request for half, the second prayer. -/
namespace Talmud.ImprisoningTheInclinationForThreeDays
open Catalog

def paragraph8 : List String := ["אמרי", "הואיל", "ועת", "רצון", "הוא", "ניבעי", "רחמי", "איצרא", "דעבירה", "בעו", "רחמי", "אימסר", "בידייהו"]
def paragraph9 : List String := ["חבשוהו", "תלתא", "יומי", "איבעו", "ביעתא", "בת", "יומא", "לחולה", "ולא", "אשכחו", "אמרו", "היכי", "נעביד", "ניבעי", "פלגא", "פלגא", "מרקיעא", "לא", "יהבי", "כחלינהו", "לעיניה", "אהני", "ביה", "דלא", "איגרי", "איניש", "בקרובתיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev daysImprisoned : Nat := 3
abbrev granted (half : Bool) (prayed : Bool) : Bool := prayed && !half

theorem textualCase  :
    ((words.drop 13).take 3 = ["חבשוהו", "תלתא", "יומי"]) ∧
    (daysImprisoned = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 26).take 6 = ["ניבעי", "פלגא", "פלגא", "מרקיעא", "לא", "יהבי"]) ∧
    (granted true p = false ∧ granted false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ImprisoningTheInclinationForThreeDays
