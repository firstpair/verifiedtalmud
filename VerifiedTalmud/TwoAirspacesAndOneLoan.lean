import VerifiedTalmud.Catalog
/-! 79a:14–19. Model effective control of the single lent place, with the other still controlled by the husband. Use true for a roof loan or her roof and false for a courtyard loan or her courtyard. This preserves the alternative to the loan inference. -/
namespace Talmud.TwoAirspacesAndOneLoan
open Catalog

def paragraph14 : List String := ["במאי", "עסקינן", "אילימא", "בגג", "דידה", "וחצר", "דידה", "למה", "לי", "אויר", "הגג"]
def paragraph15 : List String := ["אלא", "בגג", "דידיה", "וחצר", "דידיה", "כי", "הגיע", "לאויר", "הגג", "מאי", "הוי"]
def paragraph16 : List String := ["אלא", "פשיטא", "בגג", "דידה", "וחצר", "דידיה", "אימא", "סיפא", "הוא", "מלמעלה", "והיא", "מלמטה", "וזרקו", "לה", "כיון", "שיצא", "מרשות", "הגג", "נמחק", "או", "נשרף", "הרי", "זו", "מגורשת", "ואי", "בגג", "דידה", "וחצר", "דידיה", "אמאי", "מגורשת", "אלא", "בגג", "דידיה", "וחצר", "דידה"]
def paragraph17 : List String := ["רישא", "בגג", "דידה", "וחצר", "דידיה", "סיפא", "בגג", "דידיה", "וחצר", "דידה"]
def paragraph18 : List String := ["אלא", "לאו", "דאושלה", "מקום", "דחד", "מקום", "מושלי", "אינשי", "תרי", "מקומות", "לא", "מושלי", "אינשי"]
def paragraph19 : List String := ["א\"ל", "מידי", "איריא", "דלמא", "הא", "כדאיתא", "והא", "כדאיתא", "רישא", "בגג", "דידה", "וחצר", "דידיה", "סיפא", "בגג", "דידיה", "וחצר", "דידה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev received (atRoof roofHers yardHers : Bool) := if atRoof then roofHers else yardHers
abbrev oneLoan (atRoof lentRoof : Bool) := atRoof == lentRoof

theorem textualCase (r : Bool) :
    ((words.drop 72).take 9 = ["דחד", "מקום", "מושלי", "אינשי", "תרי", "מקומות", "לא", "מושלי", "אינשי"]) ∧
    (oneLoan true r ≠ oneLoan false r ∧ (oneLoan true r && oneLoan false r) = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a r : Bool) :
    ((words.drop 84).take 15 = ["דלמא", "הא", "כדאיתא", "והא", "כדאיתא", "רישא", "בגג", "דידה", "וחצר", "דידיה", "סיפא", "בגג", "דידיה", "וחצר", "דידה"]) ∧
    (received a r (!r) = oneLoan a r) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.TwoAirspacesAndOneLoan
