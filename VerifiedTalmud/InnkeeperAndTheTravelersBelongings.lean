import VerifiedTalmud.Catalog
/-! 122a:16–17. Bundle the staff, bag and scroll as one corroborating exhibit set. Compare with this case only. Use the reply as a sufficient example of credibility without imposing a universal requirement. -/
namespace Talmud.InnkeeperAndTheTravelersBelongings
open Catalog

def paragraph16 : List String := ["מתני׳", "אמרו", "לו", "מעשה", "בבני", "לוי", "שהלכו", "לצוער", "עיר", "התמרים", "וחלה", "אחד", "מהם", "והביאוהו", "בפונדק", "ובחזרתם", "אמרו", "לפונדקית", "איה", "חברנו", "נומית", "להם", "מת", "וקברתיו", "והשיאו", "את", "אשתו", "ולא", "תהא", "כהנת", "כפונדקית"]
def paragraph17 : List String := ["אמר", "להו", "לכשתהא", "כפונדקית", "נאמנת", "הפונדקית", "הוציאה", "להם", "מקלו", "ותרמילו", "וספר", "תורה", "שהיה", "בידו:"]

def words : List String := paragraph16 ++ paragraph17
abbrev comparable (report exhibits : Bool) := report && exhibits

theorem textualCase (r e : Bool) :
    ((words.drop 22).take 5 = ["מת", "וקברתיו", "והשיאו", "את", "אשתו"] ∧
     (words.drop 36).take 9 = ["הפונדקית", "הוציאה", "להם", "מקלו", "ותרמילו", "וספר", "תורה", "שהיה", "בידו:"]) ∧
    (comparable r e = false ↔ r = false ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

theorem consequence (r : Bool) :
    ((words.drop 33).take 3 = ["לכשתהא", "כפונדקית", "נאמנת"]) ∧
    (comparable r true ≠ comparable r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.InnkeeperAndTheTravelersBelongings
