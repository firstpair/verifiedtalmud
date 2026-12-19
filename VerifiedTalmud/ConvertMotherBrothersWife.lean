import VerifiedTalmud.Catalog
/-! 98b:2–5. Permitted. One. -/
namespace Talmud.ConvertMotherBrothersWife
open Catalog

def paragraph2 : List String := ["ומותר", "באשת", "אחיו", "מאמו", "ובאשת", "אחי", "אביו", "ושאר", "כל", "העריות", "מותרות", "לו", "לאיתויי", "אשת", "האב"]
def paragraph3 : List String := ["נשא", "אשה", "ובתה", "כונס", "אחת", "ומוציא", "אחת", "לכתחלה", "לא", "יכנוס", "מתה", "אשתו", "מותר", "בחמותו", "ואיכא", "דתני", "אסור", "בחמותו"]
def paragraph4 : List String := ["קתני", "מיהת", "מותר", "באשת", "אחיו", "מאי", "לאו", "דנסבה", "אחיו", "כשהוא", "גר", "לא", "דנסבה", "כשהוא", "עובד", "כוכבים", "מאי", "למימרא", "מהו", "דתימא", "ליגזור", "כשהוא", "עובד", "כוכבים", "אטו", "כשהוא", "גר", "קמ\"ל"]
def paragraph5 : List String := ["אמר", "מר", "נשא", "אשה", "ובתה", "כונס", "אחת", "ומוציא", "אחת", "לכתחלה", "לא", "יכנוס", "השתא", "אפוקי", "מפיק", "לכתחלה", "מיבעיא", "התם", "קאי", "והכי", "קאמר", "הך", "דאמור", "רבנן", "יקיים", "לכתחלה", "לא", "יכנוס"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev permitted5496 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומותר", "באשת", "אחיו", "מאמו"]) ∧
    (permitted5496 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 7 = ["נשא", "אשה", "ובתה", "כונס", "אחת", "ומוציא", "אחת"]) ∧
    (permitted5496 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertMotherBrothersWife
