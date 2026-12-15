import VerifiedTalmud.Catalog
/-! 79a:1–2. Each of these counts as selling, so he pays fourfold for a sheep and fivefold for an ox. The first flag marks the slaughter of a stolen animal, the second that an agent did it. Although elsewhere there is no agency for a transgression, here there is. -/
namespace Talmud.ThiefWhoConsecratedOrSentGifts
open Catalog

def paragraph1 : List String := ["גנב", "והקדיש", "גנב", "והקיף", "גנב", "והחליף", "גנב", "ונתן", "במתנה", "גנב", "ופרע", "חובו", "גנב", "ופרע", "בהקיפו", "גנב", "ושלח", "סבלונות", "בבית", "חמיו", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def paragraph2 : List String := ["מאי", "קמ\"ל", "אשמעינן", "רישא", "גנב", "ונתן", "לאחר", "וטבח", "דיש", "שליח", "לדבר", "עבירה", "אע\"ג", "דבכל", "התורה", "כולה", "אין", "שליח", "לדבר", "עבירה", "הכא", "יש", "שליח", "לדבר", "עבירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev penaltyFor (ox : Bool) : Nat := if ox then 5 else 4
abbrev agentCounts (theftSlaughter agentActed : Bool) : Bool := theftSlaughter && agentActed

theorem textualCase  :
    ((words.drop 15).take 9 = ["גנב", "ושלח", "סבלונות", "בבית", "חמיו", "משלם", "תשלומי", "ארבעה", "וחמשה"]) ∧
    (penaltyFor true = 5 ∧ penaltyFor false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 44).take 5 = ["הכא", "יש", "שליח", "לדבר", "עבירה"]) ∧
    (agentCounts t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThiefWhoConsecratedOrSentGifts
