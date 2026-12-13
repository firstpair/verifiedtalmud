import VerifiedTalmud.Catalog

namespace Talmud.PrimaryCeiling
open Catalog

/- SOURCE: Shabbat 97b:1–3.
MODELING: Test the objection to attributing extra liabilities to Rabbi using an explicit assumption that thirty-nine also bounds the total. Count nonoverlapping additional liabilities. -/

def ceiling (p : Person) (total : Nat) := p=rabi ∧ total≤39

def charge (primary : Nat) (secondary : Nat) (total : Nat) := total=primary+secondary

theorem maximalInstance (primary : Nat) (secondary : Nat) (total : Nat) : ceiling rabi total → charge primary secondary total → primary=39 → secondary=0 := by
  unfold ceiling charge at *
  grind

theorem missingPremise (primary : Nat) (secondary : Nat) (total : Nat) : charge primary secondary total → primary<39 → (ceiling rabi total ↔ secondary≤39-primary) := by
  unfold ceiling charge at *
  grind

end Talmud.PrimaryCeiling
