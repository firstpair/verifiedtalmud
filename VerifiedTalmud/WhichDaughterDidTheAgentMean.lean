import VerifiedTalmud.Catalog
/-! 51b:7–8, 51b:9. In Rava’s reading there is one adult and one minor. An adult needs agency, and the initial financial reason for preferring the minor is neutralized only if her sister also lets the father keep the consideration. The reply gives priority to a responsibility already resting on the father. This reason is decisive exactly when agency and equal financial benefit leave a choice. -/
namespace Talmud.WhichDaughterDidTheAgentMean
open Catalog

def paragraph7 : List String := ["הא", "בוגרות", "קתני", "מאי", "בוגרות", "בוגרות", "דעלמא", "אי", "הכי", "מאי", "למימרא"]
def paragraph8 : List String := ["הכא", "במאי", "עסקינן", "דשויתיה", "שליח", "מהו", "דתימא", "כי", "מקבל", "קידושי", "אדעתה", "דידה", "קא", "מקבל", "קמ\"ל", "דלא", "שביק", "איניש", "מידי", "דאית", "ליה", "הנאה", "מיניה"]
def paragraph9 : List String := ["מי", "לא", "עסקינן", "דאמרה", "ליה", "קידושי", "לדידך", "אפ\"ה", "לא", "שביק", "איניש", "מצוה", "דרמיא", "עליה", "ועביד", "מצוה", "דלא", "רמיא", "עליה"]
def context51bp6 : List String := ["אמר", "לך", "רבא", "הכא", "במאי", "עסקינן", "כשאין", "שם", "אלא", "גדולה", "וקטנה"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9

def possibleAdult (agent keepsMoney : Bool) := agent && keepsMoney
def preferYounger (agent keepsMoney priorDuty : Bool) :=
  !possibleAdult agent keepsMoney || priorDuty

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context51bp6.drop 0).take 3 = ["אמר", "לך", "רבא"]) else
  false

theorem financialFactor (a k : Bool) :
    (inPassage «rava» = true ∧
     (context51bp6.drop 6).take 5 = ["כשאין", "שם", "אלא", "גדולה", "וקטנה"] ∧
     (words.drop 3).take 4 = ["מאי", "בוגרות", "בוגרות", "דעלמא"] ∧
     (words.drop 11).take 5 = ["הכא", "במאי", "עסקינן", "דשויתיה", "שליח"] ∧
     (words.drop 29).take 5 = ["מידי", "דאית", "ליה", "הנאה", "מיניה"]) ∧
    (possibleAdult a k ≠ possibleAdult a false ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

theorem priority (a k : Bool) :
    ((context51bp6.drop 6).take 5 = ["כשאין", "שם", "אלא", "גדולה", "וקטנה"] ∧
     (words.drop 37).take 4 = ["דאמרה", "ליה", "קידושי", "לדידך"] ∧
     (words.drop 42).take 6 = ["לא", "שביק", "איניש", "מצוה", "דרמיא", "עליה"]) ∧
    (preferYounger a k true ≠ preferYounger a k false ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.WhichDaughterDidTheAgentMean
