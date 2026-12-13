import VerifiedTalmud.Catalog

namespace Talmud.CompoteDebt
open Catalog
set_option autoImplicit false

def compotes (t r : Nat) := (t=800 ∧ t+r=1000)

theorem deficit (t r : Nat) (h : compotes t r) : r=200 ∧ 4*r=t := by
  unfold compotes at *
  grind

theorem additional (t r k : Nat) (h : compotes t r) : (t+k≥1000 ↔ k≥r) ∧ (k=r → 5*k=1000) := by
  unfold compotes at *
  grind

end Talmud.CompoteDebt
