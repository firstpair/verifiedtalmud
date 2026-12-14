import VerifiedTalmud.Catalog

namespace Talmud.JoiningDay
open Catalog

/- SOURCE: Niddah 72a:7–8.
MODELING: Model only the school of Hillel’s stated distinction about a following day joining within an eleven-day interval. No classification beyond that interval. -/

def within (day : Nat) := 1≤day ∧ day≤11

def joins (day : Nat) := 1≤day ∧ day+1≤11

theorem uniqueException (day : Nat) : within day ∧ ¬joins day ↔ day=11 := by
  unfold within joins at *
  grind

theorem losingTheDistinction (day : Nat) : joins day ∧ ¬joins (day+1) ↔ day=10 := by
  unfold joins at *
  grind

end Talmud.JoiningDay
