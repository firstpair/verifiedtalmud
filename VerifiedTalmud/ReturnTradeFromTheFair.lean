import VerifiedTalmud.Catalog
/-! 33a:3–5. Encode the stated local sale presumption as absent for the gentile and present for the Israelite. Under the suggested reasoning, an available local market undermines the explanation for traveling to sell ordinary goods. -/
namespace Talmud.ReturnTradeFromTheFair
open Catalog

def paragraph3 : List String := ["ת\"ר", "עובד", "כוכבים", "ההולך", "ליריד", "בין", "בהליכה", "בין", "בחזרה", "מותר", "ישראל", "ההולך", "ליריד", "בהליכה", "מותר", "בחזרה", "אסור"]
def paragraph4 : List String := ["מאי", "שנא", "ישראל", "דבחזרה", "אסור", "דאמרי", "עבודת", "כוכבים", "זבין", "דמי", "עבודת", "כוכבים", "איכא", "בהדיה", "עובד", "כוכבים", "נמי", "נימא", "עבודת", "כוכבים", "זבין", "דמי", "עבודת", "כוכבים", "איכא", "בהדיה"]
def paragraph5 : List String := ["אלא", "עובד", "כוכבים", "אמרינן", "גלימא", "זבין", "חמרא", "זבין", "ישראל", "נמי", "נימא", "אימור", "גלימא", "זבין", "חמרא", "זבין", "אי", "איתא", "דה\"ל", "הכא", "הוה", "מזבין", "ליה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev trade (returning localAlternative : Bool) := !returning || !localAlternative

theorem textualCase (r : Bool) :
    ((words.drop 1).take 9 = ["עובד", "כוכבים", "ההולך", "ליריד", "בין", "בהליכה", "בין", "בחזרה", "מותר"] ∧
     (words.drop 10).take 7 = ["ישראל", "ההולך", "ליריד", "בהליכה", "מותר", "בחזרה", "אסור"]) ∧
    (trade r false ≠ trade r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a : Bool) :
    ((words.drop 47).take 4 = ["גלימא", "זבין", "חמרא", "זבין"] ∧
     (words.drop 62).take 4 = ["הכא", "הוה", "מזבין", "ליה:"]) ∧
    (trade true a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReturnTradeFromTheFair
