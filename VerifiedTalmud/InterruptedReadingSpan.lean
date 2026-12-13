import VerifiedTalmud.Catalog

namespace Talmud.InterruptedReadingSpan
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:3:7.
MODELING: In Yohanan's ruling take the original segment as an interval. The replacement reader covers the text from the restart point through the end with both blessings. Assume the first reader could not supply the closing blessing. Measure only the original portion outside the replacement's complete reading. -/

def fullSpan (p : Person) (start : Nat) (stopAt : Nat) (resumeAt : Nat) (finish : Nat) := p=«rabbi-yochanan-b-napacha» ∧ start≤resumeAt ∧ resumeAt≤stopAt ∧ stopAt≤finish ∧ finish-resumeAt=finish-start

theorem uniqueAdequateRestart (start : Nat) (stopAt : Nat) (resumeAt : Nat) (finish : Nat) : start≤resumeAt → resumeAt≤stopAt → stopAt≤finish → (fullSpan «rabbi-yochanan-b-napacha» start stopAt resumeAt finish ↔ resumeAt=start) := by
  unfold fullSpan at *
  grind

theorem costOfMereContinuation (start : Nat) (stopAt : Nat) (finish : Nat) : start<stopAt → stopAt≤finish → ¬fullSpan «rabbi-yochanan-b-napacha» start stopAt stopAt finish ∧ (finish-start)-(finish-stopAt)=stopAt-start := by
  unfold fullSpan at *
  grind

end Talmud.InterruptedReadingSpan
