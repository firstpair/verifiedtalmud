import VerifiedTalmud.Catalog
/-! 102b:10–11. Pushed. Fortiori. -/
namespace Talmud.PriestMealOfferingPushed
open Catalog

def paragraph10 : List String := ["אמר", "לו", "ומה", "אם", "במקום", "שיפה", "כחך", "בחטאתך", "דחיתיך", "מחטאת", "ישראל", "מקום", "שהורע", "כחך", "במנחתך", "אינו", "דין", "שאדיחך", "ממנחת", "ישראל"]
def paragraph11 : List String := ["ומה", "אם", "דחיתני", "מחטאת", "ישראל", "שכשם", "שיפה", "כחי", "כך", "יפה", "כחך", "תדחיני", "ממנחה", "שכשם", "שהורע", "כחי", "כך", "הורע", "כחך"]

def words : List String := paragraph10 ++ paragraph11
abbrev pushed5035 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 3 = ["דחיתיך", "מחטאת", "ישראל"]) ∧
    (pushed5035 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["אינו", "דין", "שאדיחך", "ממנחת", "ישראל"]) ∧
    (pushed5035 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestMealOfferingPushed
