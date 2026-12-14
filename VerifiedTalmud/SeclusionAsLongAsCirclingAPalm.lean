import VerifiedTalmud.Catalog
/-! 4a:9. The numbers are a length of time and the time needed for defilement. Seclusion counts once it lasts as long as defilement would take. The tanna, written in abbreviation, is not linked. The baraita equates it with the time needed to circle a palm tree; p stands for that time. -/
namespace Talmud.SeclusionAsLongAsCirclingAPalm
open Catalog

def words : List String := ["ורמינהי", "(במדבר", "ה,", "יג)", "ונסתרה", "וכמה", "שיעור", "סתירה", "לא", "שמענו", "כשהוא", "אומר", "והיא", "נטמאה", "הוי", "אומר", "כדי", "טומאה", "כדי", "ביאה", "כדי", "העראה", "כדי", "חזרת", "דקל", "דברי", "ר\"א"]

abbrev secludedEnough (minutes needed : Nat) : Bool := decide (needed ≤ minutes)

theorem textualCase (n : Nat) :
    ((words.drop 5).take 5 = ["וכמה", "שיעור", "סתירה", "לא", "שמענו"]) ∧
    (secludedEnough n n = true ∧ secludedEnough 0 (n + 1) = false) := by
  refine ⟨by decide, ?_⟩
  simp [secludedEnough]

theorem consequence (m p : Nat) :
    ((words.drop 22).take 3 = ["כדי", "חזרת", "דקל"]) ∧
    (secludedEnough m p = true ↔ p ≤ m) := by
  refine ⟨by decide, ?_⟩
  simp [secludedEnough]

end Talmud.SeclusionAsLongAsCirclingAPalm
