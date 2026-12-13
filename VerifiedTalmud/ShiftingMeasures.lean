import VerifiedTalmud.Catalog

namespace Talmud.ShiftingMeasures
open Catalog

/- SOURCE: Yoma 80a:6–10.
MODELING: An exact record retains amount in a common unit. Only the numerical threshold is tested. Ignore non-quantitative prerequisites, especially the awareness objection to a later smaller threshold. No current legal measure is assigned. -/

def record (p : Person) (actual written : Nat) :=
  p = «rabbi-elazar-b-pedat» ∧ written = actual

theorem complete (a n : Nat) :
    record «rabbi-elazar-b-pedat» a n ↔ ∀ k : Nat, (k ≤ n ↔ k ≤ a) := by
  constructor
  · rintro ⟨_,rfl⟩ k
    exact Iff.rfl
  · intro h
    exact ⟨rfl, Nat.le_antisymm ((h n).mp (Nat.le_refl n)) ((h a).mpr (Nat.le_refl a))⟩

theorem lost (old changed actual written : Nat)
    (h : record «rabbi-elazar-b-pedat» actual written) :
    (old ≤ actual ∧ ¬ changed ≤ written) ↔ old ≤ actual ∧ actual < changed := by
  rw [h.2]
  omega

theorem insufficient (old large : Nat) (h : old < large) :
    ∃ a b, record «rabbi-elazar-b-pedat» a a ∧ record «rabbi-elazar-b-pedat» b b ∧
      old ≤ a ∧ old ≤ b ∧ a < large ∧ large ≤ b := by
  exact ⟨old,large,⟨rfl,rfl⟩,⟨rfl,rfl⟩,Nat.le_refl _,Nat.le_of_lt h,h,Nat.le_refl _⟩

theorem ambiguity (a b lo hi : Nat) :
    ((lo ≤ a ∧ ¬ hi ≤ a) ∧ (lo ≤ b ∧ ¬ hi ≤ b)) ↔
    lo ≤ min a b ∧ max a b < hi := by
  omega

end Talmud.ShiftingMeasures
