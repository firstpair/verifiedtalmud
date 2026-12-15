import VerifiedTalmud.Catalog
/-! 32a:12–13. Fix the absence of an active kick. Compare the full-width obstruction with the animal lying to one side. Apply the proposed reconciliation only to the alternatives discussed, with an unobstructed side available precisely when the way is not blocked. -/
namespace Talmud.RoomToPassTheObstruction
open Catalog

def paragraph12 : List String := ["ותסברא", "הא", "סייעי", "בעיא", "לא", "מסתייא", "דלא", "מסייעי", "אלא", "מקשה", "נמי", "קשיא", "טעמא", "דבעטה", "הא", "הוזקה", "ממילא", "פטור", "והא", "מתני'", "דממילא", "וקתני", "חייב"]
def paragraph13 : List String := ["מתני'", "דפסקה", "לאורחא", "כשלדא", "הכא", "כגון", "דרבעה", "בחד", "גיסא", "איבעי", "לה", "לסגויי", "באידך", "גיסא"]

def words : List String := paragraph12 ++ paragraph13
abbrev liable (active blocked : Bool) := active || blocked

theorem textualCase (b : Bool) :
    ((words.drop 12).take 6 = ["טעמא", "דבעטה", "הא", "הוזקה", "ממילא", "פטור"] ∧
     (words.drop 23).take 4 = ["מתני'", "דפסקה", "לאורחא", "כשלדא"]) ∧
    (liable false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 28).take 9 = ["כגון", "דרבעה", "בחד", "גיסא", "איבעי", "לה", "לסגויי", "באידך", "גיסא"]) ∧
    (liable true b ≠ liable false b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RoomToPassTheObstruction
