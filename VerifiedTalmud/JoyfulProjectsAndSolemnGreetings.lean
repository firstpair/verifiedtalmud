import VerifiedTalmud.Catalog
/-! 14b:9–10. After unanswered fasts, the explanation qualifies both building and planting by joy. Other business restrictions are outside this test. Members do not exchange greetings among themselves. A solemn reply is given to someone outside the group who initiates a greeting. -/
namespace Talmud.JoyfulProjectsAndSolemnGreetings
open Catalog

def paragraph9 : List String := ["עברו", "אלו", "ולא", "נענו", "ממעטין", "במשא", "ומתן", "ובבנין", "ובנטיעה:", "תנא", "בבנין", "בנין", "של", "שמחה", "נטיעה", "נטיעה", "של", "שמחה", "אי", "זהו", "בנין", "של", "שמחה", "זה", "הבונה", "בית", "חתנות", "לבנו", "אי", "זו", "היא", "נטיעה", "של", "שמחה", "זה", "הנוטע", "אבוורנקי", "של", "מלכים:"]
def paragraph10 : List String := ["ובשאילת", "שלום:", "תנו", "רבנן", "חברים", "אין", "שאילת", "שלום", "ביניהן", "עמי", "הארץ", "ששואלין", "מחזירין", "להם", "בשפה", "רפה", "ובכובד", "ראש", "והן", "מתעטפין", "ויושבין", "כאבלים", "וכמנודין", "כבני", "אדם", "הנזופין", "למקום", "עד", "שירחמו", "עליהם", "מן", "השמים"]

def words : List String := paragraph9 ++ paragraph10
abbrev reduce299 (building planting joyful : Bool) := (building || planting) && joyful
abbrev response299 (outsider greets : Bool) := if outsider && greets then "quiet reply" else "no exchange"

theorem textualCase (j : Bool) :
    ((words.drop 11).take 7 = ["בנין", "של", "שמחה", "נטיעה", "נטיעה", "של", "שמחה"]) ∧
    (reduce299 true false j = j ∧ reduce299 false true j = j) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (o g : Bool) :
    ((words.drop 43).take 5 = ["חברים", "אין", "שאילת", "שלום", "ביניהן"] ∧
     (words.drop 48).take 9 = ["עמי", "הארץ", "ששואלין", "מחזירין", "להם", "בשפה", "רפה", "ובכובד", "ראש"]) ∧
    (response299 o g = "quiet reply" ↔ o = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases g <;> decide

end Talmud.JoyfulProjectsAndSolemnGreetings
