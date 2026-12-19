import VerifiedTalmud.Catalog
/-! 19a:17–19. Hand sowing and plowing for trees each supply a case without the other activity. Assume the wall and all other conditions are fixed. Exclude artificial watering. The question about lateral roots continues onto 19b, where disturbance of the soil provides a reason independent of that proposed mechanism. -/
namespace Talmud.SeedsAndPlowsIndependent
open Catalog

def paragraph17 : List String := ["מרחיקין", "את", "הזרעים", "ואת", "המחרישה", "וכו':", "זרעים", "תיפוק", "ליה", "משום", "מחרישה", "במפולת", "יד"]
def paragraph18 : List String := ["מחרישה", "ותיפוק", "ליה", "משום", "זרעים", "בחורש", "לאילנות", "ותיפוק", "ליה", "משום", "מיא", "תנא", "בארץ", "ישראל", "קאי", "דכתיב", "(דברים", "יא,", "יא)", "למטר", "השמים", "תשתה", "מים"]
def paragraph19 : List String := ["למימרא", "דזרעים"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
def context19bp1 : List String := ["לצדדין", "קא", "משתרשי", "והא", "תנן", "המבריך", "את", "הגפן", "בארץ", "אם", "אין", "על", "גבה", "עפר", "שלשה", "טפחים", "לא", "יביא", "זרע", "עליה"]
def context19bp2 : List String := ["ותני", "עלה", "אבל", "זורע", "את", "הצדדין", "אילך", "ואילך", "אמר", "רבי", "חגא", "בשם", "רבי", "יוסי", "מפני", "שמחלידין", "את", "הקרקע", "ומעלין", "עפר", "תיחוח:"]
def requiresDistance (seed plow irrigation : Bool) := seed || plow || irrigation

theorem textualCase  :
    ((words.drop 6).take 7 = ["זרעים", "תיפוק", "ליה", "משום", "מחרישה", "במפולת", "יד"] ∧
     (words.drop 13).take 7 = ["מחרישה", "ותיפוק", "ליה", "משום", "זרעים", "בחורש", "לאילנות"]) ∧
    (((context19bp1.drop 0).take 3 = ["לצדדין", "קא", "משתרשי"] ∧ (context19bp2.drop 14).take 7 = ["מפני", "שמחלידין", "את", "הקרקע", "ומעלין", "עפר", "תיחוח:"]) ∧ (requiresDistance true false false = true ∧ requiresDistance false true false = true ∧ requiresDistance false false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (seeds plowing : Bool) :
    ((words.drop 32).take 4 = ["למטר", "השמים", "תשתה", "מים"] ∧
     (words.drop 36).take 2 = ["למימרא", "דזרעים"]) ∧
    (((context19bp1.drop 0).take 3 = ["לצדדין", "קא", "משתרשי"] ∧ (context19bp2.drop 14).take 7 = ["מפני", "שמחלידין", "את", "הקרקע", "ומעלין", "עפר", "תיחוח:"]) ∧ (requiresDistance seeds plowing false = true ↔ seeds = true ∨ plowing = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases seeds <;> cases plowing <;> decide

end Talmud.SeedsAndPlowsIndependent
