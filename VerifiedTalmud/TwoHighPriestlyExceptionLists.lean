import VerifiedTalmud.Catalog
/-! 73a:8–10. Compare the Yom Kippur bull and daily tenth as distinct from the bull for all commandments. Exactly one of the former pair is selected. Mark membership in each named exception. Require neither status to exclude the duty. -/
namespace Talmud.TwoHighPriestlyExceptionLists
open Catalog

def paragraph8 : List String := ["ומקריב", "אונן", "ואינו", "אוכל", "ואינו", "חולק", "ונוטל", "חלק", "בראש", "ומקריב", "חלק", "בראש", "ומשמש", "בשמנה", "כלים", "ופטור", "על", "טומאת", "מקדש", "וקדשיו", "וכל", "עבודות", "יום", "הכפורים", "אינן", "כשירות", "אלא", "בו"]
def paragraph9 : List String := ["וכולן", "נוהגות", "במרובה", "בגדים", "חוץ", "מפר", "הבא", "על", "כל", "המצות"]
def paragraph10 : List String := ["וכולן", "נוהגות", "במשוח", "שעבר", "חוץ", "מפר", "יום", "הכפורים", "ועשירית", "האיפה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev byGarments (allCommands : Bool) := !allCommands
abbrev formerAnointed (dayBull tenth : Bool) := !dayBull && !tenth

theorem textualCase (b : Bool) :
    ((words.drop 28).take 10 = ["וכולן", "נוהגות", "במרובה", "בגדים", "חוץ", "מפר", "הבא", "על", "כל", "המצות"]) ∧
    (byGarments false = true ∧ formerAnointed b (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b t : Bool) :
    ((words.drop 32).take 6 = ["חוץ", "מפר", "הבא", "על", "כל", "המצות"] ∧
     (words.drop 42).take 6 = ["חוץ", "מפר", "יום", "הכפורים", "ועשירית", "האיפה"]) ∧
    ((byGarments a && formerAnointed b t) = true ↔ a = false ∧ b = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases t <;> decide

end Talmud.TwoHighPriestlyExceptionLists
