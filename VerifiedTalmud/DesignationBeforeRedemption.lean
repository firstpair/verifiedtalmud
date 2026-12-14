import VerifiedTalmud.Catalog
/-! 13a:4–6. The first flag says it was redeemed, the second that the owner refused to redeem it. Redemption takes precedence; only when he refuses does he break its neck. The first flag says the brothers intend the mitzva, the second that the time is the present. At first they intended the mitzva and levirate marriage came first; now ḥalitza does. -/
namespace Talmud.DesignationBeforeRedemption
open Catalog

def paragraph4 : List String := ["מתני׳", "לא", "רצה", "לפדותו", "עורפו", "מאחוריו", "וקוברו", "מצות", "הפדייה", "קודמת", "למצות", "עריפה", "שנאמר", "(שמות", "יג,", "יג)", "אם", "לא", "תפדה", "וערפתו"]
def paragraph5 : List String := ["מצות", "יעידה", "קודמת", "למצות", "הפדייה", "שנאמר", "(שמות", "כא,", "ח)", "אשר", "לא", "יעדה", "והפדה"]
def paragraph6 : List String := ["מצות", "הייבום", "קודמת", "למצות", "חליצה", "בראשונה", "שהיו", "מתכוונין", "לשם", "מצוה", "ועכשיו", "שאין", "מתכוונין", "לשם", "מצוה", "אמרו", "מצות", "חליצה", "קודמת", "למצות", "יבום"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mustBreakNeck (redeemed refused : Bool) : Bool := !redeemed && refused
abbrev levirateFirst (intendMitzva nowadays : Bool) : Bool := intendMitzva && !nowadays

theorem textualCase  :
    ((words.drop 1).take 6 = ["לא", "רצה", "לפדותו", "עורפו", "מאחוריו", "וקוברו"]) ∧
    (mustBreakNeck false true = true ∧ mustBreakNeck true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 48).take 6 = ["אמרו", "מצות", "חליצה", "קודמת", "למצות", "יבום"]) ∧
    (levirateFirst a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DesignationBeforeRedemption
