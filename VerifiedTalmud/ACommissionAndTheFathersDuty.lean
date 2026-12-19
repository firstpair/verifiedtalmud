import VerifiedTalmud.Catalog
/-! 64b:7–9. Take the plural as speaking of adult daughters in general. A particular adult daughter becomes a candidate by appointment. With a financial advantage only for the younger, that advantage can explain the preference. Equalize the proceeds by the adult daughter’s offer. The replacement rationale appeals to the duty falling on him for the younger daughter. Model these as explanations of an unspecified acceptance. -/
namespace Talmud.ACommissionAndTheFathersDuty
open Catalog

def paragraph7 : List String := ["והא", "בוגרות", "קתני", "מאי", "בוגרות", "בוגרות", "דעלמא"]
def paragraph8 : List String := ["פשיטא", "בוגרות", "מאי", "עבידתייהו", "הכא", "במאי", "עסקינן", "דשויתיה", "שליח", "מהו", "דתימא", "כי", "מקבל", "קידושי", "אדעתא", "דידה", "קא", "מקבל", "קמ\"ל", "לא", "שביק", "איניש", "מידי", "דאית", "ליה", "הנאה", "מיניה", "ועביד", "מידי", "דלית", "ליה", "הנאה", "מיניה"]
def paragraph9 : List String := ["מי", "לא", "עסקינן", "דאמרה", "ליה", "קדושיי", "לך", "אפ\"ה", "לא", "שביק", "איניש", "מצוה", "דרמיא", "עליה", "ועביד", "מצוה", "דלא", "רמיא", "עליה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def byGain (keepsBoth : Bool) := !keepsBoth
def preferYounger (appointed keepsBoth duty : Bool) :=
  !appointed || byGain keepsBoth || duty

theorem textualCase (appointed : Bool) :
    ((words.drop 0).take 3 = ["והא", "בוגרות", "קתני"] ∧
     (words.drop 5).take 2 = ["בוגרות", "דעלמא"] ∧
     (words.drop 14).take 2 = ["דשויתיה", "שליח"] ∧
     (words.drop 26).take 8 = ["לא", "שביק", "איניש", "מידי", "דאית", "ליה", "הנאה", "מיניה"]) ∧
    (preferYounger appointed false false ≠ preferYounger appointed true false ↔ appointed = true) := by
  refine ⟨by decide, ?_⟩
  cases appointed <;> decide

theorem consequence (duty : Bool) :
    ((words.drop 43).take 4 = ["דאמרה", "ליה", "קדושיי", "לך"] ∧
     (words.drop 48).take 11 = ["לא", "שביק", "איניש", "מצוה", "דרמיא", "עליה", "ועביד", "מצוה", "דלא", "רמיא", "עליה"]) ∧
    (preferYounger true true duty = true ↔ duty = true) := by
  refine ⟨by decide, ?_⟩
  cases duty <;> decide

end Talmud.ACommissionAndTheFathersDuty
