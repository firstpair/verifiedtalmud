import VerifiedTalmud.Catalog
/-! 29b:4. Assume the declaration is mandatory and that a court agent must have been appointed in court. Compare a hypothetical optional declaration. Without it, silence would satisfy the reporting test alone. -/
namespace Talmud.AReplacementAgentOfTheCourt
open Catalog

def words : List String := ["אלא", "כי", "תיבעי", "לכו", "כי", "משוי", "שליח", "בב\"ד", "או", "אפילו", "שלא", "בב\"ד", "אמרו", "ליה", "הא", "לא", "מבעיא", "לן", "מדקתני", "אלא", "אומר", "שליח", "ב\"ד", "אני"]

abbrev validReport (court required claimsCourt : Bool) := (required = true → claimsCourt = true) ∧ (claimsCourt = true → court = true)

theorem textualCase (c r : Bool) :
    ((words.drop 4).take 8 = ["כי", "משוי", "שליח", "בב\"ד", "או", "אפילו", "שלא", "בב\"ד"] ∧
     (words.drop 19).take 5 = ["אלא", "אומר", "שליח", "ב\"ד", "אני"]) ∧
    (validReport c true r ↔ c = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (m : Bool) :
    ((words.drop 18).take 6 = ["מדקתני", "אלא", "אומר", "שליח", "ב\"ד", "אני"]) ∧
    (validReport false m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AReplacementAgentOfTheCourt
