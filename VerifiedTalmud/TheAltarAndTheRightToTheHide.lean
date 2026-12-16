import VerifiedTalmud.Catalog
/-! 103a:1–3. For the burnt offering, keep altar acceptance separate from fulfillment through proper intent. The wrong designation leaves a counterexample when the altar accepts. For either owner the burnt offering belongs to the highest class. Compare the lesser class where the owner retains the hide. -/
namespace Talmud.TheAltarAndTheRightToTheHide
open Catalog

def paragraph1 : List String := ["מתני׳", "כל", "שלא", "זכה", "המזבח", "בבשרה", "לא", "זכו", "כהנים", "בעורה", "שנאמר", "(ויקרא", "ז,", "ח)", "עולת", "איש", "עולה", "שעלתה", "לאיש"]
def paragraph2 : List String := ["עולה", "שנשחטה", "שלא", "לשמה", "אע\"פ", "שלא", "עלתה", "לבעלים", "עורה", "לכהנים", "אחד", "עולת", "האיש", "ואחד", "עולת", "האשה", "עורותיהן", "לכהנים"]
def paragraph3 : List String := ["עורות", "קדשים", "קלים", "לבעלים", "עורות", "קדשי", "קדשים", "לכהנים", "קל", "וחומר", "ומה", "אם", "עולה", "שלא", "זכו", "בבשרה", "זכו", "בעורה", "קדשי", "קדשים", "שזכו", "בבשרה", "אינו", "דין", "שיזכו", "בעורה", "אין", "מזבח", "יוכיח", "שאין", "לו", "עור", "בכל", "מקום:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev hide143 (altar highest : Bool) := altar && highest
abbrev credit143 (altar intended : Bool) := altar && intended

theorem textualCase (a : Bool) :
    ((words.drop 1).take 9 = ["כל", "שלא", "זכה", "המזבח", "בבשרה", "לא", "זכו", "כהנים", "בעורה"] ∧
     (words.drop 19).take 10 = ["עולה", "שנשחטה", "שלא", "לשמה", "אע\"פ", "שלא", "עלתה", "לבעלים", "עורה", "לכהנים"]) ∧
    ((hide143 a true && !credit143 a false) = a ∧ hide143 false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    ((words.drop 29).take 8 = ["אחד", "עולת", "האיש", "ואחד", "עולת", "האשה", "עורותיהן", "לכהנים"] ∧
     (words.drop 37).take 8 = ["עורות", "קדשים", "קלים", "לבעלים", "עורות", "קדשי", "קדשים", "לכהנים"]) ∧
    ((hide143 true h = true ↔ h = true) ∧ hide143 true false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheAltarAndTheRightToTheHide
