import VerifiedTalmud.Catalog
/-! 14b:14. Divide the alley into equal numbers of unit intervals indexed from the inner end. The final inner interval qualifies and the first outer one does not. For every nonempty half there is an allowed interval and also an interval inside the full alley beyond the allowance. The feared extension does not cancel the first. -/
namespace Talmud.ThePostAtTheAlleyMidpoint
open Catalog

def words : List String := ["תנא", "עשה", "לחי", "לחצי", "מבוי", "אין", "לו", "אלא", "חצי", "מבוי", "פשיטא", "אלא", "אימא", "יש", "לו", "חצי", "מבוי", "הא", "נמי", "פשיטא", "מהו", "דתימא", "ליחוש", "דילמא", "אתי", "לאישתמושי", "בכוליה", "קמ\"ל"]

abbrev inner165 (half position : Nat) := position < half

theorem textualCase (h : Nat) :
    ((words.drop 1).take 9 = ["עשה", "לחי", "לחצי", "מבוי", "אין", "לו", "אלא", "חצי", "מבוי"] ∧
     (words.drop 13).take 4 = ["יש", "לו", "חצי", "מבוי"]) ∧
    (0 < h → inner165 h (h-1) ∧ ¬ inner165 h h) := by
  refine ⟨by decide, ?_⟩
  unfold inner165
  omega

theorem consequence (h : Nat) :
    ((words.drop 22).take 6 = ["ליחוש", "דילמא", "אתי", "לאישתמושי", "בכוליה", "קמ\"ל"]) ∧
    (0 < h → inner165 h 0 ∧ h < 2*h ∧ ¬ inner165 h h) := by
  refine ⟨by decide, ?_⟩
  unfold inner165
  omega

end Talmud.ThePostAtTheAlleyMidpoint
