import VerifiedTalmud.Catalog
/-! 109a:1. Limit the comparison to agreements of at most seven years. Year numbers start at one. The beam entitlement belongs to the agreement as a whole. -/
namespace Talmud.FlaxAndSycamoreInTheSevenYearTerm
open Catalog

def words : List String := ["מתני׳", "המקבל", "שדה", "מחבירו", "לשנים", "מועטות", "לא", "יזרענה", "פשתן", "ואין", "לו", "בקורות", "שקמה", "קיבלה", "הימנו", "לז'", "שנים", "שנה", "ראשונה", "יזרענה", "פשתן", "ויש", "לו", "בקורות", "שקמה:"]

abbrev beams55 (term : Nat) := term = 7
abbrev flax55 (term year : Nat) := beams55 term ∧ year = 1

theorem textualCase (t y : Nat) :
    ((words.drop 4).take 9 = ["לשנים", "מועטות", "לא", "יזרענה", "פשתן", "ואין", "לו", "בקורות", "שקמה"]) ∧
    (t < 7 → ¬ flax55 t y ∧ ¬ beams55 t) := by
  refine ⟨by decide, ?_⟩
  unfold flax55 beams55
  omega

theorem consequence (y : Nat) :
    ((words.drop 17).take 8 = ["שנה", "ראשונה", "יזרענה", "פשתן", "ויש", "לו", "בקורות", "שקמה:"]) ∧
    (1 ≤ y → ((beams55 7 ∧ ¬ flax55 7 y) ↔ 2 ≤ y)) := by
  refine ⟨by decide, ?_⟩
  unfold flax55 beams55
  omega

end Talmud.FlaxAndSycamoreInTheSevenYearTerm
