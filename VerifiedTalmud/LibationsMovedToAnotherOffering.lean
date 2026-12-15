import VerifiedTalmud.Catalog
/-! 79b:6–8. The flags mark that another offering was slaughtered at that time and that the libations were left overnight. Mattityah ben Yehuda teaches they serve another offering only when one is slaughtered then; he has no catalog entry and the module is left unnamed. Same flags. Then they are treated as disqualified by being left overnight. -/
namespace Talmud.LibationsMovedToAnotherOffering
open Catalog

def paragraph6 : List String := ["התני", "מתתיה", "בן", "יהודה", "כגון", "שהיה", "זבח", "זבוח", "באותה", "שעה"]
def paragraph7 : List String := ["אבל", "אין", "זבח", "זבוח", "באותה", "שעה", "מאי", "נפסל", "בלינה", "אדתני", "סיפא", "אם", "לאו", "יפסלו", "בלינה", "ליפלוג", "וליתני", "בדידה", "במה", "דברים", "אמורים", "שהיתה", "זבח", "זבוח", "באותה", "שעה", "אבל", "אין", "זבח", "זבוח", "באותה", "שעה", "לא"]
def paragraph8 : List String := ["הכי", "נמי", "קא", "אמר", "במה", "דברים", "אמורים", "שהיה", "זבח", "זבוח", "באותה", "שעה", "אבל", "אין", "זבח", "זבוח", "באותה", "שעה", "נעשה", "כמי", "שנפסלו", "בלינה", "ופסולין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev usableElsewhere (otherReady leftOvernight : Bool) : Bool := otherReady && !leftOvernight

theorem textualCase (r o : Bool) :
    ((words.drop 4).take 6 = ["כגון", "שהיה", "זבח", "זבוח", "באותה", "שעה"]) ∧
    (usableElsewhere r o = true ↔ r = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 61).take 5 = ["נעשה", "כמי", "שנפסלו", "בלינה", "ופסולין"]) ∧
    (usableElsewhere false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LibationsMovedToAnotherOffering
