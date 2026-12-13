import VerifiedTalmud.Catalog

namespace Talmud.MarthaAllowance
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:11:3.
MODELING: Use only the reported two seah per day for Martha. Assume no replenishment, no other uses, and whole units. -/

def budget (p : Person) (days : Nat) (stock : Nat) (leftOver : Nat) := p=«marta-the-daughter-of-boethus» ∧ stock=2*days+leftOver

theorem shortReserve (days : Nat) (stock : Nat) (leftOver : Nat) : budget «marta-the-daughter-of-boethus» days stock leftOver → stock<2*(days+1) → leftOver≤1 := by
  unfold budget at *
  grind

theorem uniqueDuration (days : Nat) (stock leftOver d r : Nat) : budget «marta-the-daughter-of-boethus» days stock leftOver → budget «marta-the-daughter-of-boethus» d stock r → leftOver<2 → r<2 → days=d ∧ leftOver=r := by
  unfold budget at *
  grind

end Talmud.MarthaAllowance
