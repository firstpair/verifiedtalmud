import VerifiedTalmud.Catalog
/-! 137a:27. Use hours since the start of the first day. A full week from recovery requires reaching at least the original hour on day eight. Isolate only the counting convention. At the start of the eighth day a positive first-day offset still leaves an interval to complete. -/
namespace Talmud.SevenCompleteDaysAfterRecovery
open Catalog

def words : List String := ["לא", "עדיף", "יום", "הבראתו", "מיום", "הולדו", "דאילו", "יום", "הולדו", "לא", "בעינן", "מעת", "לעת", "ואילו", "יום", "הבראתו", "בעינן", "מעת", "לעת:"]

abbrev elapsed263 (start finish : Nat) := 7 * 24 + start ≤ finish
abbrev calendar263 (finish : Nat) := 7 * 24 ≤ finish

theorem textualCase (h t : Nat) :
    ((words.drop 7).take 6 = ["יום", "הולדו", "לא", "בעינן", "מעת", "לעת"] ∧
     (words.drop 14).take 5 = ["יום", "הבראתו", "בעינן", "מעת", "לעת:"]) ∧
    (elapsed263 h (168 + t) ↔ h ≤ t) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed263
  omega

theorem consequence (h : Nat) :
    ((words.drop 0).take 6 = ["לא", "עדיף", "יום", "הבראתו", "מיום", "הולדו"]) ∧
    (h < 24 → ((calendar263 168 ∧ ¬ elapsed263 h 168) ↔ 0 < h)) := by
  refine ⟨by decide, ?_⟩
  unfold calendar263 elapsed263
  omega

end Talmud.SevenCompleteDaysAfterRecovery
