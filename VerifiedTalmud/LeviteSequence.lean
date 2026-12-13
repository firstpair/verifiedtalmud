import VerifiedTalmud.Catalog

namespace Talmud.LeviteSequence
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 1:1:17.
MODELING: Transfer to the second Levite competes with designation by the first. The agency analogy motivates the ordering test. No simultaneous verdict. -/

def complaint (via source : Person) (transfer designation : Nat) :=
  via = «rabbi-yochanan-b-napacha» ∧ source = «rabbi-yannai» ∧ transfer < designation

theorem revocation (t d : Nat) (ne : t ≠ d) :
    ¬ complaint «rabbi-yochanan-b-napacha» «rabbi-yannai» t d ↔ d < t := by
  simp [complaint]
  <;> omega

theorem crossing (t d lag : Nat) :
    (complaint «rabbi-yochanan-b-napacha» «rabbi-yannai» t d ∧
      d < t + lag) ↔ t < d ∧ d - t < lag := by
  simp [complaint]
  <;> omega

end Talmud.LeviteSequence
