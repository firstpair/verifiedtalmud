import VerifiedTalmud.Catalog
import VerifiedTalmud.OvernightThroughPassover
/-! 17b:1. Use the Passover overnight premise from the previous side. Measuring time in whole units, waiting just the remaining interval reaches the permitted boundary, or leaves one free if it has already passed. Under the same interpretation any departure still earlier than the remaining interval fails the test. This expresses the lower bound on waiting without fixing a clock hour. -/
namespace Talmud.TurningHomeInTheMorning
open Catalog

def words : List String := ["דכתיב", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהליך"]

def context17ap9 : List String := ["אלא", "למאי", "הלכתא", "כתביה", "רחמנא", "לחג", "הסוכות", "לאקושי", "לחג", "המצות", "מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"]
def context17ap10 : List String := ["והתם", "מנלן"]
def afterWait (now morning : Nat) := now + (morning - now)

theorem textualCase (now morning : Nat) :
    ((words.drop 4).take 2 = ["ופנית", "בבקר"]) ∧
    (((context17ap9.drop 10).take 10 = ["מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"] ∧ (context17ap10.drop 0).take 2 = ["והתם", "מנלן"]) ∧ (OvernightThroughPassover.leave morning (afterWait now morning) = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  have h : morning ≤ now + (morning - now) := by omega
  exact decide_eq_true h

theorem consequence (now morning w : Nat) :
    ((words.drop 6).take 2 = ["והלכת", "לאהליך"]) ∧
    (((context17ap9.drop 10).take 10 = ["מה", "חג", "המצות", "טעון", "לינה", "אף", "חג", "הסוכות", "טעון", "לינה"] ∧ (context17ap10.drop 0).take 2 = ["והתם", "מנלן"]) ∧ (w < morning - now → OvernightThroughPassover.leave morning (now+w) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [OvernightThroughPassover.leave]
  omega

end Talmud.TurningHomeInTheMorning
