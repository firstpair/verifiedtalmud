import VerifiedTalmud.Catalog
/-! 62b:8. The first flag marks stealing from a thief, the second an act of theft. Only one who steals from the owner pays double. The first flag marks that the animal came from a thief, the second that he slaughtered or sold it. He does not pay fourfold or fivefold. -/
namespace Talmud.ThiefAfterThiefPaysNoDouble
open Catalog

def words : List String := ["אין", "הגונב", "אחר", "הגנב", "משלם", "תשלומי", "כפל", "ולא", "הטובח", "ולא", "המוכר", "אחר", "הגנב", "משלם", "תשלומי", "ארבעה", "וחמשה:"]

abbrev paysDouble (fromThief stole : Bool) : Bool := stole && !fromThief
abbrev paysFourOrFive (fromThief slaughteredOrSold : Bool) : Bool := slaughteredOrSold && !fromThief

theorem textualCase (s : Bool) :
    ((words.drop 0).take 7 = ["אין", "הגונב", "אחר", "הגנב", "משלם", "תשלומי", "כפל"]) ∧
    (paysDouble true s = false ∧ paysDouble false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 7).take 9 = ["ולא", "הטובח", "ולא", "המוכר", "אחר", "הגנב", "משלם", "תשלומי", "ארבעה"]) ∧
    (paysFourOrFive true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThiefAfterThiefPaysNoDouble
