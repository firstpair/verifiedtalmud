import VerifiedTalmud.Catalog
/-! 17a:13–14. Measure awards in half units to avoid rounding. Compare ordinary walking with the stated pebble case. Treat the first loss as direct and the second as consequential. All amounts in the equation use half units for awards. -/
namespace Talmud.FirstAndSecondVesselsUnderfoot
open Catalog

def paragraph13 : List String := ["מתני׳", "כיצד", "הרגל", "מועדת", "לשבר", "בדרך", "הלוכה", "הבהמה", "מועדת", "להלך", "כדרכה", "ולשבר"]
def paragraph14 : List String := ["היתה", "מבעטת", "או", "שהיו", "צרורות", "מנתזין", "מתחת", "רגליה", "ושברה", "את", "הכלים", "משלם", "חצי", "נזק", "דרסה", "על", "הכלי", "ושברתו", "ונפל", "על", "כלי", "ושברו", "על", "הראשון", "משלם", "נזק", "שלם", "ועל", "האחרון", "משלם", "חצי", "נזק"]

def words : List String := paragraph13 ++ paragraph14
abbrev twiceDue (direct indirect : Nat) := 2 * direct + indirect

theorem textualCase (n : Nat) :
    ((words.drop 7).take 5 = ["הבהמה", "מועדת", "להלך", "כדרכה", "ולשבר"] ∧
     (words.drop 16).take 10 = ["צרורות", "מנתזין", "מתחת", "רגליה", "ושברה", "את", "הכלים", "משלם", "חצי", "נזק"]) ∧
    (twiceDue n 0 = twiceDue 0 n ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold twiceDue
  omega

theorem consequence (a b : Nat) :
    ((words.drop 26).take 8 = ["דרסה", "על", "הכלי", "ושברתו", "ונפל", "על", "כלי", "ושברו"] ∧
     (words.drop 34).take 10 = ["על", "הראשון", "משלם", "נזק", "שלם", "ועל", "האחרון", "משלם", "חצי", "נזק"]) ∧
    (twiceDue a b + b = 2 * (a+b)) := by
  refine ⟨by decide, ?_⟩
  unfold twiceDue
  omega

end Talmud.FirstAndSecondVesselsUnderfoot
