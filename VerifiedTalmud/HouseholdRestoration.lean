import VerifiedTalmud.Catalog

namespace Talmud.HouseholdRestoration
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 9:7:1.
MODELING: Use the fixed sequence of surviving sons from the Israelite, Levite and priest. Count losses in the stated order, distinguishing the first and last states where neither entitlement exists. -/

def householdRestoration (losses : Nat) (tithe : Prop) (teruma : Prop) := losses≤3 ∧ (tithe ↔ losses=1) ∧ (teruma ↔ losses=2)

theorem criterion (losses : Nat) : householdRestoration losses False False ↔ losses=0 ∨ losses=3 := by
  unfold householdRestoration at *
  grind

theorem consequence (losses : Nat) (h : householdRestoration losses True False) : householdRestoration (losses+1) False True := by
  unfold householdRestoration at *
  grind

end Talmud.HouseholdRestoration
