import VerifiedTalmud.Catalog

namespace Talmud.ChairReturn
open Catalog
set_option autoImplicit false

def schedule (p : Person) (pairs drags total : Nat) :=
  (p = «shimon-bar-yochai» ∨ drags = 0) ∧ total = 2*pairs + drags

theorem dispute (n k t : Nat) (a : schedule «shimon-bar-yochai» n k t) :
    k > 0 ↔ t > 2*n := by
  unfold schedule at a
  omega

theorem unavoidable (t : Nat) :
    (∀ n k, schedule «shimon-bar-yochai» n k t → k > 0) ↔ t % 2 = 1 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have g := h (t/2) 0 ⟨Or.inl rfl,by omega⟩
    omega
  · intro h n k a
    unfold schedule at a
    omega

end Talmud.ChairReturn
