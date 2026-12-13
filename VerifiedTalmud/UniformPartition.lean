import VerifiedTalmud.Catalog

namespace Talmud.UniformPartition
open Catalog
set_option autoImplicit false

/- Discrete partition heights and a hypothetical cap on the
   possible masonry height. No numerical engineering estimate. -/
def partition (p : Person) (height cap wall cloth : Nat) :=
  p = «abaye» ∧ wall + cloth = height ∧ wall ≤ cap ∧ (wall = 0 ∨ cloth = 0)

theorem short_cap (h k w c : Nat) (lt : k < h) :
    partition «abaye» h k w c ↔ w = 0 ∧ c = h := by
  simp [partition]
  omega

theorem wall_possible (h k : Nat) (pos : 0 < h) :
    (∃ w c, partition «abaye» h k w c ∧ w > 0) ↔ h ≤ k := by
  constructor
  · rintro ⟨w,c,a,b⟩
    have r := a.2
    omega
  · intro ok
    exact ⟨h,0,⟨rfl,by omega⟩,pos⟩

theorem partial_plan (h k : Nat) (lo : 0 < k) (hi : k < h) :
    k + (h-k) = h ∧ ¬partition «abaye» h k k (h-k) := by
  rw [short_cap h k _ _ hi]
  omega

end Talmud.UniformPartition
