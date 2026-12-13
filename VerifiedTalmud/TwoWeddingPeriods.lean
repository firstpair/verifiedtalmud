import VerifiedTalmud.Catalog

namespace Talmud.TwoWeddingPeriods
open Catalog

/- SOURCE: Ketubot 7a:15–16.
MODELING: Represent the two answers for a widow's marriage. The one-day or seven-day figure governs blessings, while the three-day figure governs rejoicing. -/

def table (blessings : Nat) (joy : Nat) (widower : Prop) := joy=3 ∧ (widower → blessings=1) ∧ (¬widower → blessings=7)

theorem resolvingTheObjection (blessings : Nat) (joy : Nat) (widower : Prop) : table blessings joy widower → blessings≠joy ∧ (blessings<joy ↔ widower) := by
  unfold table
  by_cases h : widower <;> grind

theorem ambiguousDuration (blessings : Nat) (joy : Nat) : table 1 3 True ∧ table 7 3 False ∧ ¬(table blessings joy True ∧ table blessings joy False) := by
  unfold table at *
  grind

end Talmud.TwoWeddingPeriods
