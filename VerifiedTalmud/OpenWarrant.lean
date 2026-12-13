import VerifiedTalmud.Catalog

namespace Talmud.OpenWarrant
open Catalog
set_option autoImplicit false

/-! Counts of admitted places and of distinct guests are kept separate. -/
def count (p : Person) (n : Nat) :=
  (p = «king-david» ∧ n = 2) ∨ (p = «absalom» ∧ n = 200)

def pooled (writer recruiter : Person) (uses repeats : Nat) :=
  ∃ group guests, count writer group ∧ count recruiter guests ∧
    uses * group = guests + repeats

theorem exact_balance (uses repeats : Nat) :
    pooled «king-david» «absalom» uses repeats ↔
      100 ≤ uses ∧ repeats = 2 * (uses - 100) := by
  simp [pooled,count,show «absalom» ≠ «king-david» by decide,
    show «king-david» ≠ «absalom» by decide]
  omega

theorem fresh_pairs (uses : Nat) :
    pooled «king-david» «absalom» uses 0 ↔ uses = 100 := by
  rw [exact_balance]
  omega

theorem compatible_repeats (n : Nat) :
    (∃ uses, pooled «king-david» «absalom» uses n) ↔ ∃ k, n = 2*k := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u-100,((exact_balance _ _).mp h).2⟩
  · rintro ⟨k,rfl⟩
    exact ⟨100+k,(exact_balance _ _).mpr (by omega)⟩

theorem fixed_pair_impossible (uses repeats : Nat)
    (h : pooled «king-david» «absalom» uses repeats) :
    ¬ 2 * (uses-1) ≤ repeats := by
  rw [exact_balance] at h
  omega

end Talmud.OpenWarrant
