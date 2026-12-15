import VerifiedTalmud.Catalog
/-! 58b:12–14. Restrict the comparison to an intervening betrothal before day thirty. Absence of certainty in the second formulation means doubt. The separate agency case records legal effect first and honest performance of the commission second. -/
namespace Talmud.InterveningBetrothalBeforeThirtyDays
open Catalog

def paragraph12 : List String := ["מתני׳", "האומר", "לחבירו", "צא", "וקדש", "לי", "אשה", "פלונית", "והלך", "וקדשה", "לעצמו", "מקודשת", "לשני", "וכן", "האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שלשים", "יום", "ובא", "אחר", "וקידשה", "בתוך", "שלשים", "יום", "מקודשת", "לשני", "בת", "ישראל", "לכהן", "תאכל", "בתרומה"]
def paragraph13 : List String := ["מעכשיו", "ולאחר", "שלשים", "יום", "ובא", "אחר", "וקידשה", "בתוך", "שלשים", "יום", "מקודשת", "ואינה", "מקודשת", "בת", "ישראל", "לכהן", "או", "בת", "כהן", "לישראל", "לא", "תאכל", "בתרומה"]
def paragraph14 : List String := ["גמ׳", "האומר", "לחבירו", "צא", "וקדש", "תנא", "מה", "שעשה", "עשוי", "אלא", "שנהג", "בו", "מנהג", "רמאות", "ותנא", "דידן", "הלך", "נמי", "דקתני", "הלך", "ברמאות"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev secondCertain (fromNow : Bool) (day : Nat) := day < 30 ∧ ¬ fromNow
abbrev agentCase := (true, false)

theorem textualCase (d : Nat) :
    ((words.drop 20).take 11 = ["לאחר", "שלשים", "יום", "ובא", "אחר", "וקידשה", "בתוך", "שלשים", "יום", "מקודשת", "לשני"] ∧
     (words.drop 36).take 13 = ["מעכשיו", "ולאחר", "שלשים", "יום", "ובא", "אחר", "וקידשה", "בתוך", "שלשים", "יום", "מקודשת", "ואינה", "מקודשת"]) ∧
    (d < 30 → secondCertain false d ∧ ¬ secondCertain true d) := by
  refine ⟨by decide, ?_⟩
  simp [secondCertain]

theorem consequence  :
    ((words.drop 65).take 8 = ["מה", "שעשה", "עשוי", "אלא", "שנהג", "בו", "מנהג", "רמאות"]) ∧
    (agentCase.1 = true ∧ agentCase.2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterveningBetrothalBeforeThirtyDays
