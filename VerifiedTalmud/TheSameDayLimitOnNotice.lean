import VerifiedTalmud.Catalog
/-! 113a:3. Use calendar day indices for dispatch and return. A zero day difference permits a later hour on the same day. Other conditions for the sanction remain separate. Once return falls on a later day the intermediary might have forgotten. This defeats the inference without proving actual forgetfulness. -/
namespace Talmud.TheSameDayLimitOnNotice
open Catalog

def words : List String := ["ולא", "אמרן", "אלא", "דאתי", "ביומיה", "אבל", "לא", "אתי", "ביומיה", "לא", "אימא", "אישתלויי", "אשתלי"]

abbrev timely502 (sent home : Nat) := sent = home

theorem textualCase (s h : Nat) :
    ((words.drop 0).take 5 = ["ולא", "אמרן", "אלא", "דאתי", "ביומיה"]) ∧
    (s ≤ h → (timely502 s h ↔ h-s = 0)) := by
  refine ⟨by decide, ?_⟩
  unfold timely502
  omega

theorem consequence (s h d : Nat) :
    ((words.drop 5).take 8 = ["אבל", "לא", "אתי", "ביומיה", "לא", "אימא", "אישתלויי", "אשתלי"]) ∧
    (s < h → ¬ timely502 s (h+d)) := by
  refine ⟨by decide, ?_⟩
  unfold timely502
  omega

end Talmud.TheSameDayLimitOnNotice
