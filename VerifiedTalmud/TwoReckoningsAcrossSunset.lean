import VerifiedTalmud.Catalog
/-! 25b:19–20. Use consecutive calendar dates for the two deliveries. A common counting interval preserves their one-day separation. At the first candidate onset the later count has yet to reach its boundary. Both possibilities are retained. -/
namespace Talmud.TwoReckoningsAcrossSunset
open Catalog

def paragraph19 : List String := ["דבר", "אחר", "שאם", "תלד", "נקבה", "לפני", "שקיעת", "החמה", "וסנדל", "לאחר", "שקיעת", "החמה"]
def paragraph20 : List String := ["מונה", "תחלת", "נדה", "לראשון", "ותחלת", "נדה", "לאחרון"]

def words : List String := paragraph19 ++ paragraph20
abbrev starts114 (d span : Nat) := (d + span, d + 1 + span)

theorem textualCase (d n : Nat) :
    ((words.drop 2).take 10 = ["שאם", "תלד", "נקבה", "לפני", "שקיעת", "החמה", "וסנדל", "לאחר", "שקיעת", "החמה"]) ∧
    ((starts114 d n).2 = (starts114 d n).1 + 1) := by
  refine ⟨by decide, ?_⟩
  unfold starts114
  omega

theorem consequence (x d n : Nat) :
    ((words.drop 12).take 7 = ["מונה", "תחלת", "נדה", "לראשון", "ותחלת", "נדה", "לאחרון"]) ∧
    ((x ≥ (starts114 d n).1 ∧ x < (starts114 d n).2) ↔ x = d + n) := by
  refine ⟨by decide, ?_⟩
  unfold starts114
  omega

end Talmud.TwoReckoningsAcrossSunset
