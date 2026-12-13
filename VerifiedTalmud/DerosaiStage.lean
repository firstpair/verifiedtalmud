import VerifiedTalmud.Catalog

namespace Talmud.DerosaiStage
open Catalog
set_option autoImplicit false

/-! SOURCE The same culinary benchmark is used with two actions.
MODEL only the stated threshold, with no numerical fraction assigned. -/
inductive Act where | returnCovered | cookOnCoals deriving DecidableEq
def reached (mark : Person → Nat) (level : Nat) := mark «ben-derosai» ≤ level
def allows (mark : Person → Nat) (level : Nat) (action : Act) :=
  reached mark level ∧ action = .returnCovered
def bars (mark : Person → Nat) (level : Nat) (action : Act) :=
  reached mark level ∧ action = .cookOnCoals

theorem compatible (m : Person → Nat) (n : Nat) :
    (allows m n .returnCovered ∧ bars m n .cookOnCoals) ↔ m «ben-derosai» ≤ n := by
  simp [allows,bars,reached]

theorem no_contradiction (m : Person → Nat) (n : Nat) (a : Act) :
    ¬(allows m n a ∧ bars m n a) := by
  cases a <;> simp [allows,bars]

theorem threshold_crossed (m : Person → Nat) (n d : Nat) :
    (¬reached m n ∧ reached m (n+d)) ↔
    n < m «ben-derosai» ∧ m «ben-derosai»-n ≤ d := by
  unfold reached
  omega

end Talmud.DerosaiStage
