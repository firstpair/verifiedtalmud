import VerifiedTalmud.Catalog

namespace Talmud.HirelingCalculation
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:2:12.
MODELING: The reply to Samuel bar Abba invokes prorating as for hired labor. Illustrate in ordinary twelve-month units, excluding intercalation. -/

def full (years : Nat) (term : Nat) := term≤12*years

def prorated (years : Nat) (months : Nat) (term : Nat) := term≤12*years+months

theorem partialYear (years : Nat) (months : Nat) (term : Nat) : prorated years months term ∧ ¬full years term ↔ 0<term-12*years ∧ term-12*years≤months := by
  unfold full prorated at *
  grind

theorem noSkippedYear (years : Nat) (months : Nat) (term : Nat) : months<12 → term=12*(years+1) → ¬prorated years months term := by
  unfold prorated at *
  grind

end Talmud.HirelingCalculation
