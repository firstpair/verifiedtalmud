import VerifiedTalmud.Catalog

namespace Talmud.OddDelegation
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:1:1.
MODELING: Yehuda counts two elders and two judges separately. Add the fewest seats needed to avoid a tie, restricting the correction to at most one. -/

def panel (p : Person) (elders : Nat) (judges : Nat) (extra : Nat) (total : Nat) := p=«rabbi-yehudah-b-ilai» ∧ elders=2 ∧ judges=2 ∧ extra≤1 ∧ total=elders+judges+extra ∧ ∃ k : Nat, total=2*k+1

theorem uniquePanel (elders : Nat) (judges : Nat) (extra : Nat) (total : Nat) : panel «rabbi-yehudah-b-ilai» elders judges extra total → total=5 ∧ extra=1 := by
  unfold panel at *
  grind

theorem noBalancedDivision (elders : Nat) (judges : Nat) (extra : Nat) (total : Nat) : panel «rabbi-yehudah-b-ilai» elders judges extra total → ∀ a b : Nat, a+b=total → ((3≤a) ↔ b<3) := by
  unfold panel at *
  grind

end Talmud.OddDelegation
