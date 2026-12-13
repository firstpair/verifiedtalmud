import VerifiedTalmud.Catalog

namespace Talmud.HavdalaInsertion
open Catalog
set_option autoImplicit false

def ordinaryPosition (p : Person) (n : Nat) :=
  if p = «rabbi-akiva» ∧ 4 ≤ n then n + 1 else n

theorem shifted (n : Nat) :
    ordinaryPosition «rabbi-akiva» n ≠ ordinaryPosition «rabbi-eliezer-b-hyrcanus» n ↔ 4 ≤ n := by
  simp [ordinaryPosition, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» by decide]

theorem vacancy (k : Nat) (pos : 0 < k) :
    (∃ n, 0 < n ∧ ordinaryPosition «rabbi-akiva» n = k) ↔ k ≠ 4 := by
  constructor
  · rintro ⟨n, _, rfl⟩
    simp [ordinaryPosition]
    split <;> omega
  · intro h
    by_cases lt : k < 4
    · exact ⟨k, pos, by simp [ordinaryPosition, Nat.not_le.mpr lt]⟩
    · exact ⟨k-1, by omega, by simp [ordinaryPosition, show 4 ≤ k-1 by omega]; omega⟩

end Talmud.HavdalaInsertion
