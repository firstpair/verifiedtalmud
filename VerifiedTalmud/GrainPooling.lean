import VerifiedTalmud.Catalog

namespace Talmud.GrainPooling
open Catalog
set_option autoImplicit false

/- Quantities in subdivisions of an olive. Keep the Hebrew conjunction
   in the first answer separate from the English disjunctive gloss. -/
def each (via : Person) (a b u : Nat) :=
  via = «rabbi-yirmeyah» ∧ u ≤ a ∧ u ≤ b

theorem three_tests (a b u : Nat) :
    (each «rabbi-yirmeyah» a b u → u ≤ a ∨ u ≤ b) ∧
    ((u ≤ a ∨ u ≤ b) → u ≤ a+b) := by
  simp only [each]
  omega

theorem separate_from_both (u : Nat) (hu : 1 < u) :
    ∃ a b, a+b = u ∧ a < u ∧ b < u ∧ ¬each «rabbi-yirmeyah» a b u := by
  refine ⟨1,u-1,?_⟩
  simp only [each]
  omega

theorem gap (a b u : Nat) :
    (u ≤ a ∨ u ≤ b) ∧ ¬each «rabbi-yirmeyah» a b u ↔
    min a b < u ∧ u ≤ max a b := by
  by_cases h : a ≤ b
  · simp [each,Nat.min_eq_left h,Nat.max_eq_right h]
    omega
  · have k : b ≤ a := by omega
    simp [each,Nat.min_eq_right k,Nat.max_eq_left k]
    omega

end Talmud.GrainPooling
