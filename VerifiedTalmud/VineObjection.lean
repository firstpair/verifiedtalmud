import VerifiedTalmud.Catalog

namespace Talmud.VineObjection
open Catalog
set_option autoImplicit false

def reply (asker : Person) (d h : Nat) := asker=«rebbi-zachariah-the-son-in-law-of-rebbi-levi» ∧ 3<d ∧ 6<h

theorem simultaneous (d h k : Nat) : reply «rebbi-zachariah-the-son-in-law-of-rebbi-levi» (d+k) (h+k) ↔ max (4-d) (7-h)≤k := by
  simp only [reply, true_and, Nat.max_le, eq_self]
  omega

theorem vertical (d h : Nat) : (¬∃ k, reply «rebbi-zachariah-the-son-in-law-of-rebbi-levi» (d+k) h) ↔ h≤6 := by
  constructor
  · intro x
    apply Classical.byContradiction
    intro n
    exact x ⟨4,rfl,by omega,by omega⟩
  · rintro a ⟨k,_,_,b⟩
    omega

end Talmud.VineObjection
