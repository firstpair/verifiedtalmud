import VerifiedTalmud.Catalog
/-! 24a:16–17. Fix the particular treatment of the hide under discussion. Redeemed means a disqualified consecrated animal after redemption. Compare the day-based rule with the two status-based rules. Leave authorship of the firstborn ruling open. -/
namespace Talmud.TwoGroundsForTheHideRestriction
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "אין", "מרגילין", "ביום", "טוב", "כיוצא", "בו", "אין", "מרגילין", "בבכור", "ולא", "בפסולי", "המוקדשין"]
def paragraph17 : List String := ["בשלמא", "ביו\"ט", "דקא", "טרח", "טירחא", "דלא", "חזי", "ליה", "אלא", "בכור", "מאן", "תנא"]

def words : List String := paragraph16 ++ paragraph17
abbrev restricted (festival firstborn redeemed : Bool) := festival || firstborn || redeemed

theorem textualCase (f r : Bool) :
    ((words.drop 2).take 12 = ["אין", "מרגילין", "ביום", "טוב", "כיוצא", "בו", "אין", "מרגילין", "בבכור", "ולא", "בפסולי", "המוקדשין"]) ∧
    (restricted false f r = true ↔ f = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence (f r : Bool) :
    ((words.drop 14).take 12 = ["בשלמא", "ביו\"ט", "דקא", "טרח", "טירחא", "דלא", "חזי", "ליה", "אלא", "בכור", "מאן", "תנא"]) ∧
    (restricted true f r ≠ restricted false f r ↔ f = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

end Talmud.TwoGroundsForTheHideRestriction
