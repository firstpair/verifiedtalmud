import VerifiedTalmud.Catalog
/-! 97b:17–18. The flags mark that extra length is left over and that the mishna’s sum is exact. If six altar cubits were small, the courtyard would have length to spare, contradicting the exact sum. The Israelites’ area is 11, the priests’ 11, the altar 32, between porch and altar 22, the Sanctuary 100 and behind the ark-cover 11: together 187. -/
namespace Talmud.CourtyardLengthEastToWest
open Catalog

def paragraph17 : List String := ["וכי", "תימא", "שית", "מינייהו", "מעיקרא", "באמה", "בת", "חמשה", "מייתי", "להו", "אם", "כן", "רווחא", "לה", "עזרה"]
def paragraph18 : List String := ["דתנן", "כל", "העזרה", "היתה", "אורך", "מאה", "ושמונים", "ושבע", "על", "רוחב", "מאה", "ושלשים", "וחמש", "ממזרח", "למערב", "מאה", "שמונים", "ושבע", "מקום", "דריסת", "רגלי", "ישראל", "אחת", "עשרה", "אמה", "ומקום", "דריסת", "רגלי", "הכהנים", "אחת", "עשרה", "אמה", "המזבח", "שלשים", "ושתים", "בין", "אולם", "ולמזבח", "עשרים", "ושתים", "אמה", "ההיכל", "מאה", "אמה", "אחת", "עשרה", "אמה", "אחורי", "בית", "הכפורת"]

def words : List String := paragraph17 ++ paragraph18
abbrev courtyardLength (israel priests altar porch sanctuary behind : Nat) : Nat := israel + priests + altar + porch + sanctuary + behind
abbrev courtyardWider (extraCubits : Bool) (exact : Bool) : Bool := extraCubits && exact

theorem textualCase (e x : Bool) :
    ((words.drop 10).take 5 = ["אם", "כן", "רווחא", "לה", "עזרה"]) ∧
    (courtyardWider e x = true ↔ e = true ∧ x = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases x <;> decide

theorem consequence (a b c d e f : Nat) :
    ((words.drop 30).take 3 = ["מאה", "שמונים", "ושבע"]) ∧
    (a = 11 → b = 11 → c = 32 → d = 22 → e = 100 → f = 11 → courtyardLength a b c d e f = 187) := by
  refine ⟨by decide, ?_⟩
  unfold courtyardLength
  omega

end Talmud.CourtyardLengthEastToWest
