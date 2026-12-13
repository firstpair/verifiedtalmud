import VerifiedTalmud.Catalog

namespace Talmud.ThirtyDayReset
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:3:1–2.
MODELING: Measure elapsed whole days from the start of the unspecified thirty-day term. Compare interruption by the qualifying shave with completion as originally scheduled. Exclude unrelated partial cases. -/

def term (elapsed : Nat) (originalEnd : Nat) := originalEnd=30 ∧ elapsed≤originalEnd

def reset (elapsed : Nat) (newEnd : Nat) := newEnd=elapsed+30

theorem costOfRestarting (elapsed : Nat) (originalEnd : Nat) (newEnd : Nat) : term elapsed originalEnd → reset elapsed newEnd → newEnd-originalEnd=elapsed ∧ newEnd≤2*originalEnd := by
  unfold term reset at *
  grind

theorem remainingTime (elapsed : Nat) (originalEnd : Nat) (newEnd : Nat) : term elapsed originalEnd → reset elapsed newEnd → (2*(originalEnd-elapsed)<newEnd-elapsed ↔ 15<elapsed) := by
  unfold term reset at *
  grind

end Talmud.ThirtyDayReset
