import VerifiedTalmud.Catalog
/-! 71b:6. Stringency; the flag says whether a gentile can be an agent. He takes interest himself. -/
namespace Talmud.NoAgencyForAGentile
open Catalog

def words : List String := ["בשלמא", "סיפא", "לחומרא", "אלא", "רישא", "כיון", "דאין", "שליחות", "לנכרי", "איהו", "ניהו", "דקא", "שקיל", "מיניה", "רביתא"]

abbrev takesInterest3409 (agencyForGentile : Bool) : Bool := !agencyForGentile

theorem textualCase  :
    ((words.drop 0).take 3 = ["בשלמא", "סיפא", "לחומרא"]) ∧
    (takesInterest3409 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 10 = ["כיון", "דאין", "שליחות", "לנכרי", "איהו", "ניהו", "דקא", "שקיל", "מיניה", "רביתא"]) ∧
    (takesInterest3409 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoAgencyForAGentile
