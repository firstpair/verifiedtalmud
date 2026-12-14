import VerifiedTalmud.Catalog

namespace Talmud.FourPresentations
open Catalog

/- SOURCE: Zevachim 10b:14–16.
MODELING: Use Ishmael's four for both offerings as proposed. Count distinct corners separately. The counterexample uses two corners as in the English explanation. Equality of presentation counts need not imply equal coverage. -/

def reply (p : Person) (count : Nat) := p=«rabbi-yishmael-b-elisha» ∧ count=4

def possible (count : Nat) (corners : Nat) := 0<corners ∧ corners≤count

def bothTests (count : Nat) (corners : Nat) := count=4 ∧ corners=4

theorem remainingDistinction (count : Nat) (corners : Nat) : reply «rabbi-yishmael-b-elisha» count → possible count corners → (¬bothTests count corners ↔ corners<count) := by
  unfold reply possible bothTests at *
  grind

theorem differentDistributions (count : Nat) : reply «rabbi-yishmael-b-elisha» count → possible count 2 ∧ possible count 4 ∧ ¬bothTests count 2 ∧ bothTests count 4 := by
  unfold reply possible bothTests at *
  grind

end Talmud.FourPresentations
