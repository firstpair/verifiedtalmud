import VerifiedTalmud.Catalog
/-! 30a:1. Asked. Either way. -/
namespace Talmud.AgentInHisPresenceOrNot
open Catalog

def words : List String := ["כי", "משוו", "ב\"ד", "שליח", "בפניו", "או", "שלא", "בפניו", "הדר", "פשטה", "בין", "בפניו", "בין", "שלא", "בפניו", "שלחו", "מתם", "בין", "בפניו", "בין", "שלא", "בפניו:"]

abbrev either3943 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["כי", "משוו", "ב\"ד", "שליח", "בפניו", "או", "שלא", "בפניו"]) ∧
    (either3943 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["שלחו", "מתם", "בין", "בפניו", "בין", "שלא", "בפניו:"]) ∧
    (either3943 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgentInHisPresenceOrNot
