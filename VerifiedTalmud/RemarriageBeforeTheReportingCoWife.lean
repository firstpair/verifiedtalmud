import VerifiedTalmud.Catalog
/-! 120a:1. On this hypothesis the co-wife may remarry even before the reporting woman does. The self-protection rationale requires the reporter to have acted on her own statement. -/
namespace Talmud.RemarriageBeforeTheReportingCoWife
open Catalog

def words : List String := ["לאנסובי", "לצרה", "מקמי", "דידה", "אי", "אמרת", "צרה", "מעידה", "לחברתה", "אף", "על", "גב", "דלא", "אינסיב", "מנסבינן", "לה", "לצרה", "אי", "אמרת", "משום", "דהיא", "לא", "מקלקלא", "נפשה", "אינסיב", "מנסבינן", "לה", "לצרה", "אי", "לא", "אינסיב", "לא", "מנסבינן", "לה"]

abbrev allow68 (independent remarried : Bool) := independent || remarried

theorem textualCase (r : Bool) :
    ((words.drop 6).take 11 = ["צרה", "מעידה", "לחברתה", "אף", "על", "גב", "דלא", "אינסיב", "מנסבינן", "לה", "לצרה"]) ∧
    (allow68 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 19).take 15 = ["משום", "דהיא", "לא", "מקלקלא", "נפשה", "אינסיב", "מנסבינן", "לה", "לצרה", "אי", "לא", "אינסיב", "לא", "מנסבינן", "לה"]) ∧
    ((allow68 true r ≠ allow68 false r) ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RemarriageBeforeTheReportingCoWife
