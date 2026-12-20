import VerifiedTalmud.Catalog
import VerifiedTalmud.Lookback
/-! 2a:3, 2a:4, 2a:5. Reuse the Rabbis’ earlier bound in integer hours. Take a clean examination between the old check and discovery. It makes a strict difference precisely when it falls after the previous effective boundary. In the fixed-cycle case at the expected time the discovery itself is the boundary. Every strictly earlier contact is excluded, even if it followed the last examination. With no special exception, her count still starts at discovery. The difference equals the lesser of the elapsed time and twenty-four hours, independently of the placement of the earlier check. -/
namespace Talmud.WhichClockBeginsAtDiscovery
open Catalog

def paragraph3 : List String := ["כל", "אשה", "שיש", "לה", "וסת", "דיה", "שעתה", "והמשמשת", "בעדים", "הרי", "זו", "כפקידה", "וממעטת", "על", "יד", "מעת", "לעת", "ועל", "יד", "מפקידה", "לפקידה"]
def paragraph4 : List String := ["כיצד", "דיה", "שעתה", "היתה", "יושבת", "במטה", "ועסוקה", "בטהרות", "ופרשה", "וראתה", "היא", "טמאה", "והן", "טהורות"]
def paragraph5 : List String := ["אע\"פ", "שאמרו", "מטמאה", "מעת", "לעת", "אינה", "מונה", "אלא", "משעה", "שראתה"]
def context2ap2 : List String := ["וחכ\"א", "לא", "כדברי", "זה", "ולא", "כדברי", "זה", "אלא", "מעת", "לעת", "ממעטת", "על", "יד", "מפקידה", "לפקידה", "ומפקידה", "לפקידה", "ממעטת", "על", "יד", "מעת", "לעת"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5

open Lookback
def objectsFrom (expected : Bool) (check seen : Nat) :=
  if expected then seen else start none check seen
def countFrom (seen : Nat) := seen

theorem cloth (old cloth seen : Nat) :
    ((context2ap2.drop 8).take 7 = ["מעת", "לעת", "ממעטת", "על", "יד", "מפקידה", "לפקידה"] ∧
     (words.drop 7).take 10 = ["והמשמשת", "בעדים", "הרי", "זו", "כפקידה", "וממעטת", "על", "יד", "מעת", "לעת"]) ∧
    (old ≤ cloth → cloth ≤ seen → (objectsFrom false old seen < objectsFrom false cloth seen ↔ objectsFrom false old seen < cloth)) := by
  refine ⟨by decide, ?_⟩
  simp [objectsFrom, start, spanHours]
  omega

theorem bed (c t s : Nat) :
    ((words.drop 24).take 11 = ["היתה", "יושבת", "במטה", "ועסוקה", "בטהרות", "ופרשה", "וראתה", "היא", "טמאה", "והן", "טהורות"]) ∧
    (c ≤ t → t < s → t < objectsFrom true c s) := by
  refine ⟨by decide, ?_⟩
  simp [objectsFrom]

theorem days (c s : Nat) :
    ((words.drop 40).take 5 = ["אינה", "מונה", "אלא", "משעה", "שראתה"]) ∧
    (countFrom s - objectsFrom false c s = min (s-c) 24) := by
  refine ⟨by decide, ?_⟩
  simp [countFrom, objectsFrom, start, spanHours]
  omega

end Talmud.WhichClockBeginsAtDiscovery
