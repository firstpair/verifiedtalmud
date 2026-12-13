import VerifiedTalmud.Catalog

namespace Talmud.EligibleCoheirs
open Catalog
set_option autoImplicit false

def valid (reporter judge : Person) (sons daughters : Nat) (son : Prop) :=
  reporter = «rabbi-yishmael-b-yohanan-b-berokah» ∧ judge = «rabbi-yohanan-b-berokah» ∧
    ((son ∧ 2 ≤ sons) ∨ (¬son ∧ sons = 0 ∧ 2 ≤ daughters))

theorem sameRank (s d : Nat) :
    (valid «rabbi-yishmael-b-yohanan-b-berokah» «rabbi-yohanan-b-berokah» s d True ∨
      valid «rabbi-yishmael-b-yohanan-b-berokah» «rabbi-yohanan-b-berokah» s d False) ↔
    2 ≤ s ∨ (s = 0 ∧ 2 ≤ d) := by
  simp [valid]

theorem lossOfChoice (s d : Nat) :
    (valid «rabbi-yishmael-b-yohanan-b-berokah» «rabbi-yohanan-b-berokah» s d False ∧
      ¬valid «rabbi-yishmael-b-yohanan-b-berokah» «rabbi-yohanan-b-berokah» (s+1) d True) ↔
      s = 0 ∧ 2 ≤ d := by
  simp [valid]
  omega

end Talmud.EligibleCoheirs
