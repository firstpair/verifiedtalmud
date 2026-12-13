import VerifiedTalmud.Catalog

namespace Talmud.DividedPledge
open Catalog
set_option autoImplicit false

/- Limit herd types to all male or evenly mixed. A is the first
   transmission, B the second. Count value routed to maintenance. -/
def repair (p : Person) (trigger : Bool) (stock other : Nat) :=
  other + if p = «rabbi-eliezer-b-hyrcanus» ∧ trigger = true then stock else 0

theorem reports (mixed assets : Bool) (v w : Nat) :
    repair «rabbi-eliezer-b-hyrcanus» mixed v w ≠ repair «rabbi-eliezer-b-hyrcanus» assets v w ↔ v>0 ∧ mixed≠assets := by
  cases mixed <;> cases assets <;> simp [repair] <;> omega

theorem split (m : Bool) (v w : Nat) :
    repair «rabbi-eliezer-b-hyrcanus» m v w - repair «rabbi-yehoshua-b-hananyah» m v w = if m then v else 0 := by
  cases m <;> simp [repair,show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide]

end Talmud.DividedPledge
