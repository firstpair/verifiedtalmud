import VerifiedTalmud.Catalog
/-! 66a:1–2. She marries another. Three. -/
namespace Talmud.ThreeTimesThenDivorce
open Catalog

def paragraph1 : List String := ["ותנשא", "לאחר"]
def paragraph2 : List String := ["ניסת", "לאחר", "וראתה", "דם", "מחמת", "תשמיש", "משמשת", "פעם", "ראשונה", "ושניה", "ושלישית", "מכאן", "ואילך", "לא", "תשמש", "עד", "שתתגרש", "ותנשא", "לאחר", "ניסת", "לאחר", "וראתה", "דם", "מחמת", "תשמיש", "משמשת", "פעם", "ראשונה", "ושניה", "ושלישית", "מכאן", "ואילך", "לא", "תשמש", "עד", "שתבדוק", "עצמה"]

def words : List String := paragraph1 ++ paragraph2
abbrev times3512 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 2 = ["ותנשא", "לאחר"]) ∧
    (times3512 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["משמשת", "פעם", "ראשונה", "ושניה", "ושלישית"]) ∧
    (times3512 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeTimesThenDivorce
