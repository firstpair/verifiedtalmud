import VerifiedTalmud.Catalog
/-! 18b:14–16. Model Shmuel’s father’s explanation for keeping the orphans’ money between two portions of the family’s own money. Count abstract units lost at the two ends. No claim about the historical quantities. -/
namespace Talmud.OrphanDeposit
open Catalog

def held (p : Person) (a m b x y : Nat) :=
  p = «avuha-di-shmuel» ∧ x ≤ a ∧ y ≤ b ∧ (a-x)+m+(b-y) = a+m+b-(x+y)
theorem criterion (a m b x y : Nat) : held «avuha-di-shmuel» a m b x y ↔ x ≤ a ∧ y ≤ b := by
  simp [held]; omega
theorem anySplit (a m b t : Nat) :
    (∀ x y, x+y ≤ t → held «avuha-di-shmuel» a m b x y) ↔ t ≤ min a b := by
  constructor
  · intro h
    have := (h t 0 (by omega)).2.1
    have := (h 0 t (by omega)).2.2.1
    omega
  · intro h x y le; rw [criterion]; omega
theorem minimum (a m b t : Nat) (h : ∀ x y, x+y ≤ t → held «avuha-di-shmuel» a m b x y) :
    2*t ≤ a+b := by have := (anySplit a m b t).mp h; omega
theorem optimal (m t : Nat) : ∀ x y, x+y ≤ t → held «avuha-di-shmuel» t m t x y :=
  (anySplit t m t t).mpr (by omega)

end Talmud.OrphanDeposit
