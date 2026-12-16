import VerifiedTalmud.Catalog
/-! 27b:1. The first entry records the general direction to deliver the money when the official is present. The second records the stronger reason in the speaker’s own case. The speaker invokes responsibility for the poor of both communities. This reinforces a direction already applicable. -/
namespace Talmud.TheTownScholarAndTwoCommunities
open Catalog

def words : List String := ["חבר", "עיר", "אבל", "יש", "שם", "חבר", "עיר", "תינתן", "לחבר", "עיר", "וכ\"ש", "דעניי", "דידי", "ודידכו", "עלי", "סמיכי:"]

abbrev route116 (present homeTown visiting : Bool) := (present, present && homeTown && visiting)

theorem textualCase (a b : Bool) :
    ((words.drop 2).take 8 = ["אבל", "יש", "שם", "חבר", "עיר", "תינתן", "לחבר", "עיר"]) ∧
    ((route116 true a b).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 11).take 5 = ["דעניי", "דידי", "ודידכו", "עלי", "סמיכי:"]) ∧
    (route116 true a b = (true,true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheTownScholarAndTwoCommunities
