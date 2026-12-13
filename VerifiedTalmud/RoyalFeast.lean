import VerifiedTalmud.Catalog

namespace Talmud.RoyalFeast
open Catalog
set_option autoImplicit false

/-! MODELING use cattle alone as the common unit. The multiplier
permits either one royal establishment or several preparations. -/
def cattle (houses : Nat) (p : Person) :=
  if p = «abraham» then 3 else if p = «king-solomon» then 30 * houses else 0
def richer (houses diners : Nat) :=
  cattle houses «king-solomon» * 3 < cattle houses «abraham» * diners

theorem threshold (houses diners : Nat) :
    cattle houses «king-solomon» * 3 < cattle houses «abraham» * diners ↔
    30 * houses < diners := by
  simp [cattle,show «king-solomon» ≠ «abraham» by decide]
  omega

theorem larger_total_inconclusive (houses : Nat) (h : 0 < houses) :
    cattle houses «abraham» < cattle houses «king-solomon» ∧
    richer houses (30*houses+1) ∧ ¬richer houses (30*houses) := by
  unfold richer
  rw [threshold, threshold]
  simp [cattle,show «king-solomon» ≠ «abraham» by decide]
  omega

theorem scale_uncertainty (n : Nat) :
    (richer 1 n ∧ ¬richer 1000 n) ↔ 30 < n ∧ n ≤ 30000 := by
  unfold richer
  rw [threshold,threshold]
  omega

end Talmud.RoyalFeast
