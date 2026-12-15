import VerifiedTalmud.Catalog
/-! 17a:1–3. Track the separate exemptions for an offering and the oath prohibition when the duty was fulfilled. Fix two declarations. Count nazirite terms and oath liabilities triggered by eating, respectively. -/
namespace Talmud.TwoConditionalTermsAndRepeatedOaths
open Catalog

def paragraph1 : List String := ["תלמוד", "לומר", "להרע", "או", "להיטיב", "מה", "הטבה", "רשות", "אף", "הרעה", "רשות", "יצא", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "שאין", "הרשות", "בידו"]
def paragraph2 : List String := ["חד", "קרא", "למיפטריה", "מקרבן", "שבועה", "וחד", "למיפטריה", "מן", "לאו", "דשבועה:"]
def paragraph3 : List String := ["מתני׳", "יש", "נדר", "בתוך", "נדר", "ואין", "שבועה", "בתוך", "שבועה", "כיצד", "אמר", "הריני", "נזיר", "אם", "אוכל", "הריני", "נזיר", "אם", "אוכל", "ואכל", "חייב", "על", "כל", "אחת", "ואחת", "שבועה", "שלא", "אוכל", "שבועה", "שלא", "אוכל", "ואכל", "אינו", "חייב", "אלא", "אחת:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev exemption (optional : Bool) := (!optional,!optional)
abbrev obligations (vow ate : Bool) : Nat := if ate then (if vow then 2 else 1) else 0

theorem textualCase  :
    ((words.drop 11).take 10 = ["יצא", "נשבע", "לבטל", "את", "המצוה", "ולא", "ביטל", "שאין", "הרשות", "בידו"] ∧
     (words.drop 21).take 10 = ["חד", "קרא", "למיפטריה", "מקרבן", "שבועה", "וחד", "למיפטריה", "מן", "לאו", "דשבועה:"]) ∧
    (exemption false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 42).take 14 = ["הריני", "נזיר", "אם", "אוכל", "הריני", "נזיר", "אם", "אוכל", "ואכל", "חייב", "על", "כל", "אחת", "ואחת"] ∧
     (words.drop 56).take 11 = ["שבועה", "שלא", "אוכל", "שבועה", "שלא", "אוכל", "ואכל", "אינו", "חייב", "אלא", "אחת:"]) ∧
    ((obligations true a > obligations false a) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoConditionalTermsAndRepeatedOaths
