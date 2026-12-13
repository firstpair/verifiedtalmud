import VerifiedTalmud.Catalog

namespace Talmud.HeavenlyTroop
open Catalog
set_option autoImplicit false

/- Count the members of finitely many full troops only.
   The unboundedness premise models the absence of a troop bound. -/
def census (via : Person) (troops total : Nat) :=
  via = «rabi» ∧ total = 1000000 * troops

theorem no_total_bound (possible : Nat → Prop)
    (h : ∀ n, ∃ k, possible k ∧ k > n) (bound : Nat) :
    ∃ k t, possible k ∧ census «rabi» k t ∧ t > bound := by
  obtain ⟨k,hk,hb⟩ := h bound
  exact ⟨k,1000000*k,hk,⟨rfl,rfl⟩,by omega⟩

theorem one_only (k n : Nat) (h : census «rabi» k n) :
    (n = 1000000 ↔ k = 1) ∧ (n > 1000000 ↔ k ≥ 2) := by
  have := h.2
  omega

theorem recover_bound (k n b : Nat) (h : census «rabi» k n) :
    n ≤ 1000000*b ↔ k ≤ b := by
  have := h.2
  omega

end Talmud.HeavenlyTroop
