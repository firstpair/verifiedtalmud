import VerifiedTalmud.Catalog
/-! 102a:1. Model the knob as an independent sufficient ground under the first reading. For a knobbed bolt compare accepting the knob with insisting on a cord capable of lifting it. -/
namespace Talmud.TheKnobAndTheWeakCord
open Catalog

def words : List String := ["בשאינו", "ניטל", "באיגדו", "דמר", "סבר", "כיון", "דיש", "בראשו", "גלוסטרא", "תורת", "כלי", "עליו", "ומר", "סבר", "כיון", "דאינו", "ניטל", "באיגדו", "לא:"]

abbrev knobGround57 (knob lift : Bool) := knob || lift
abbrev cordGround57 (lift : Bool) := lift

theorem textualCase (k : Bool) :
    ((words.drop 0).take 3 = ["בשאינו", "ניטל", "באיגדו"] ∧
     (words.drop 5).take 7 = ["כיון", "דיש", "בראשו", "גלוסטרא", "תורת", "כלי", "עליו"]) ∧
    (knobGround57 k false = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (l : Bool) :
    ((words.drop 14).take 5 = ["כיון", "דאינו", "ניטל", "באיגדו", "לא:"]) ∧
    (knobGround57 true l ≠ cordGround57 l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheKnobAndTheWeakCord
