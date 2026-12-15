import VerifiedTalmud.Catalog
/-! 89b:7–8. The flag says one member has fine hands, eating far more than his share; kind 0 is a Paschal lamb group and kind 1 a picnic. The members may tell him to take his portion and leave in either case. The Tosefta says even a picnic, which is mere companionship, allows dismissal, and certainly a Paschal lamb, where he was accepted only to share the slaughter. Only fine hands justify it. -/
namespace Talmud.TakeYourPortionAndLeave
open Catalog

def paragraph7 : List String := ["ת\"ש", "בני", "חבורה", "שהיה", "ידיו", "של", "אחד", "מהן", "יפות", "רשאין", "לומר", "טול", "חלקך", "וצא", "ולא", "עוד", "אלא", "אפילו", "חמשה", "ועשו", "סיבולת", "רשאין", "לומר", "לו", "טול", "חלקך", "וצא", "שמע", "מינה"]
def paragraph8 : List String := ["מאי", "ולא", "עוד", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "פסח", "דמצי", "אמרי", "ליה", "כי", "קבלינך", "לתקוני", "זביחה", "אלא", "אפילו", "סיבולת", "נמי", "דצוותא", "בעלמא", "הוא", "רשאין", "לומר", "לו", "טול", "חלקך", "וצא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayDismiss (fineHands : Bool) (kind : Nat) : Bool := fineHands && kind ≤ 1

theorem textualCase (f : Bool) :
    ((words.drop 9).take 5 = ["רשאין", "לומר", "טול", "חלקך", "וצא"]) ∧
    (mayDismiss f 0 = f ∧ mayDismiss f 1 = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 45).take 7 = ["אלא", "אפילו", "סיבולת", "נמי", "דצוותא", "בעלמא", "הוא"]) ∧
    (mayDismiss true 1 = true ∧ mayDismiss true 0 = true ∧ mayDismiss false 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakeYourPortionAndLeave
