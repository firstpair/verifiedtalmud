import VerifiedTalmud.Catalog
/-! 9a:2. DISPUTE Compare court sizes by asking whether a pool contains enough judges to form the indicated panel. -/
namespace Talmud.PanelDisagreement
open Catalog

def canSeat (p : Person) (pool : Nat) := (if p = «rabbi-yishmael-b-elisha» then 23 else 3) ≤ pool

theorem difference (p : Person) (h : p ≠ «rabbi-yishmael-b-elisha») (n : Nat) :
    (canSeat p n ∧ ¬canSeat «rabbi-yishmael-b-elisha» n) ↔ 3 ≤ n ∧ n ≤ 22 := by
  simp [canSeat,h]; omega

theorem supplement (p : Person) (h : p ≠ «rabbi-yishmael-b-elisha») (k : Nat) :
    (∀ n, canSeat p n → canSeat «rabbi-yishmael-b-elisha» (n+k)) ↔ 20 ≤ k := by
  simp [canSeat,h]
  constructor
  · intro u; have := u 3 (Nat.le_refl _); omega
  · intros; omega

end Talmud.PanelDisagreement
