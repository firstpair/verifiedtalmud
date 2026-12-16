import VerifiedTalmud.Catalog
/-! 33b:6. Depth and the handbreadth are expressed in the same subdivisions. The threshold includes equality. The second clause identifies the entrance meant by the first. Within that case the exemption is exactly the range below one handbreadth. -/
namespace Talmud.TheEntranceBehindTheDoor
open Catalog

def words : List String := ["הא", "בהדיא", "קתני", "לה", "פתח", "שאחורי", "הדלת", "אם", "יש", "שם", "טפח", "צריך", "מזוזה", "אחרת", "ואם", "לאו", "אינו", "צריך", "מזוזה", "אחרת", "כיצד", "קתני"]

abbrev another710 (depth unitSize : Nat) := unitSize ≤ depth

theorem textualCase (d u n : Nat) :
    ((words.drop 4).take 10 = ["פתח", "שאחורי", "הדלת", "אם", "יש", "שם", "טפח", "צריך", "מזוזה", "אחרת"]) ∧
    (another710 u u ∧ (another710 d u → another710 (d + n) u)) := by
  refine ⟨by decide, ?_⟩
  unfold another710
  omega

theorem consequence (d u : Nat) :
    ((words.drop 14).take 8 = ["ואם", "לאו", "אינו", "צריך", "מזוזה", "אחרת", "כיצד", "קתני"]) ∧
    (¬ another710 d u ↔ d < u) := by
  refine ⟨by decide, ?_⟩
  unfold another710
  omega

end Talmud.TheEntranceBehindTheDoor
