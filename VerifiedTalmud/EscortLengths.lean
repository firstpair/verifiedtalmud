import VerifiedTalmud.Catalog

namespace Talmud.EscortLengths
open Catalog

/- SOURCE: Sotah 46b:15.
MODELING: Apply Rav Sheshet's measure with the ensuing qualification for a student's principal teacher. Use the given distances as minima, in arbitrary positive units per parasang. Do not apply the distances to other relationships. -/

def ordinary (p : Person) (unit : Nat) (walked : Nat) := p=«rav-sheshet» ∧ unit≤walked

def principal (unit : Nat) (walked : Nat) := 3*unit≤walked

theorem oneMoreParasang (unit : Nat) (walked : Nat) : ordinary «rav-sheshet» unit walked ∧ ¬principal unit (walked+unit) ↔ unit≤walked ∧ walked<2*unit := by
  unfold ordinary principal at *
  grind

theorem remainingWalk (unit : Nat) (walked : Nat) (extra : Nat) : ordinary «rav-sheshet» unit walked → walked=unit → (principal unit (walked+extra) ↔ 2*unit≤extra) := by
  unfold ordinary principal at *
  grind

end Talmud.EscortLengths
