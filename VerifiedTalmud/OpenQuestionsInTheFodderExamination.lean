import VerifiedTalmud.Catalog
/-! 39a:1–2. Follow the first-meal branch. Count a question for each option whose effect the text leaves open, holding the other two comparisons on their stated favorable side. Being tied and being alone are asked about separately. Counting unresolved questions does not assume the examination fails in either case. -/
namespace Talmud.OpenQuestionsInTheFodderExamination
open Catalog

def paragraph1 : List String := ["או", "דלמא", "בכל", "סעודה", "וסעודה", "אם", "תימצי", "לומר", "בסעודה", "ראשונה", "קודם", "אכילה", "או", "לאחר", "אכילה", "קודם", "אכילה", "ודאי", "מעלי", "ליה", "כסמא", "לאחר", "אכילה", "מאי", "קודם", "שתיה", "או", "לאחר", "שתיה", "וקודם", "שתיה", "ודאי", "מעלי", "ליה", "כשערי", "לאחר", "שתיה", "מאי"]
def paragraph2 : List String := ["קשור", "או", "מותר", "מותר", "ודאי", "מעלי", "ליה", "קשור", "מאי", "לבדו", "או", "עם", "חבירו", "עם", "חבירו", "ודאי", "מעלי", "ליה", "לבדו", "מאי"]

def words : List String := paragraph1 ++ paragraph2
abbrev open1558 (beforeFood beforeWater loose company : Bool) := (!beforeFood).toNat + (!beforeWater).toNat + (!loose).toNat + (!company).toNat

theorem textualCase (f w : Bool) :
    ((words.drop 15).take 9 = ["קודם", "אכילה", "ודאי", "מעלי", "ליה", "כסמא", "לאחר", "אכילה", "מאי"] ∧
     (words.drop 29).take 9 = ["וקודם", "שתיה", "ודאי", "מעלי", "ליה", "כשערי", "לאחר", "שתיה", "מאי"]) ∧
    (open1558 f w true true = 0 ↔ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (f w : Bool) :
    ((words.drop 41).take 6 = ["מותר", "ודאי", "מעלי", "ליה", "קשור", "מאי"] ∧
     (words.drop 51).take 7 = ["עם", "חבירו", "ודאי", "מעלי", "ליה", "לבדו", "מאי"]) ∧
    (open1558 f w false false = open1558 f w true true + 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.OpenQuestionsInTheFodderExamination
