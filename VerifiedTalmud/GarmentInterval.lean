import VerifiedTalmud.Catalog

namespace Talmud.GarmentInterval
open Catalog
set_option autoImplicit false

/-! DISPUTE Makkot 21b:3. MODELING one interval after a warning.
Read the gesture as in the English edition. No sanction is modeled. -/
def counts (p : Person) (full : Prop) (standard elapsed : Nat) :=
  (p = «rav-aha-b-rav-iqa» ∧ full) ∨
  (p = «rav-ashi» ∧ (full ∨ standard ≤ elapsed))

theorem inclusion (full : Prop) (standard elapsed : Nat)
    (h : counts «rav-aha-b-rav-iqa» full standard elapsed) :
    counts «rav-ashi» full standard elapsed := by
  have : «rav-aha-b-rav-iqa» ≠ «rav-ashi» := by decide
  unfold counts at *
  grind

theorem difference (full : Prop) (standard elapsed : Nat) :
    (counts «rav-ashi» full standard elapsed ∧
      ¬counts «rav-aha-b-rav-iqa» full standard elapsed) ↔
      ¬full ∧ standard ≤ elapsed := by
  have : «rav-aha-b-rav-iqa» ≠ «rav-ashi» := by decide
  unfold counts
  grind

theorem distinct_intervals (standard a b : Nat) :
    (counts «rav-ashi» False standard a ∧ counts «rav-ashi» False standard b) ↔
      standard ≤ min a b := by
  simp [counts,Nat.le_min]

theorem total_insufficient (standard : Nat) (h : 1 < standard) :
    ∃ a b, a > 0 ∧ b > 0 ∧ a + b = 2 * standard ∧
      ¬counts «rav-ashi» False standard a ∧ counts «rav-ashi» False standard b := by
  exact ⟨standard-1,standard+1,by simp [counts]; omega⟩

end Talmud.GarmentInterval
