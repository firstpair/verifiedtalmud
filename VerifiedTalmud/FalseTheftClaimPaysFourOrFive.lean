import VerifiedTalmud.Catalog
/-! 106b:4. Both pay double; the flags say he slaughtered or sold the animal, and that it is a sheep. Like the thief, the false claimant pays fourfold for a sheep and fivefold for an ox. -/
namespace Talmud.FalseTheftClaimPaysFourOrFive
open Catalog

def words : List String := ["הואיל", "וגנב", "משלם", "תשלומי", "כפל", "וטוען", "טענת", "גנב", "משלם", "תשלומי", "כפל", "מה", "גנב", "שהוא", "משלם", "כפל", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "אף", "טוען", "טענת", "גנב", "בפקדון", "כשהוא", "משלם", "תשלומי", "כפל", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה"]

abbrev payment (slaughteredSold isSheep : Bool) : Nat := if slaughteredSold then (if isSheep then 4 else 5) else 2

theorem textualCase (a : Bool) :
    ((words.drop 0).take 11 = ["הואיל", "וגנב", "משלם", "תשלומי", "כפל", "וטוען", "טענת", "גנב", "משלם", "תשלומי", "כפל"]) ∧
    (payment false a = 2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 16).take 6 = ["טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (payment true true = 4 ∧ payment true false = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FalseTheftClaimPaysFourOrFive
