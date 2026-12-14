import VerifiedTalmud.Catalog
/-! 49b:2–5. The first flag records that the true event would oblige him to pay and the second that his claim would too. In both cited cases he swore to a claim that frees him. Only a change from liability to exemption is liable. The other three changes are exempt. -/
namespace Talmud.ChangedClaimAndOath
open Catalog

def paragraph2 : List String := ["היכן", "שורי", "אמר", "לו", "איני", "יודע", "מה", "אתה", "סח", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב", "או", "נאבד", "משביעך", "אני", "ואמר", "אמן", "חייב"]
def paragraph3 : List String := ["אמר", "לנושא", "שכר", "והשוכר", "היכן", "שורי", "א\"ל", "מת", "והוא", "שנשבר", "או", "נשבה", "נשבר", "והוא", "שמת", "או", "נשבה", "נשבה", "והוא", "שמת", "או", "נשבר", "נגנב", "והוא", "שאבד", "אבד", "והוא", "שנגנב", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def paragraph4 : List String := ["מת", "או", "נשבר", "או", "נשבה", "והוא", "שנגנב", "או", "אבד", "משביעך", "אני", "ואמר", "אמן", "חייב", "אבד", "או", "נגנב", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "משביעך", "אני", "ואמר", "אמן", "פטור"]
def paragraph5 : List String := ["זה", "הכלל", "כל", "המשנה", "מחובה", "לחובה", "ומפטור", "לפטור", "ומפטור", "לחובה", "פטור", "מחובה", "לפטור", "חייב", "זה", "הכלל", "כל", "הנשבע", "להקל", "על", "עצמו", "חייב", "להחמיר", "על", "עצמו", "פטור:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev liable (truthLiable claimLiable : Bool) := truthLiable && !claimLiable

theorem textualCase (t c : Bool) :
    ((words.drop 4).take 5 = ["איני", "יודע", "מה", "אתה", "סח"] ∧
     (words.drop 57).take 14 = ["מת", "או", "נשבר", "או", "נשבה", "והוא", "שנגנב", "או", "אבד", "משביעך", "אני", "ואמר", "אמן", "חייב"]) ∧
    (liable true false = true ∧ (liable t c = true → t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

theorem consequence (t c : Bool) :
    ((words.drop 87).take 12 = ["כל", "המשנה", "מחובה", "לחובה", "ומפטור", "לפטור", "ומפטור", "לחובה", "פטור", "מחובה", "לפטור", "חייב"]) ∧
    (liable t c = true ↔ t = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.ChangedClaimAndOath
