import VerifiedTalmud.Catalog

namespace Talmud.WinepressLoss
open Catalog
set_option autoImplicit false

def report (p : Person) (g w : Nat) :=
  p = «rabbi-levi-b-hayyata» ∧ g = 10 ∧ w = 20

theorem compare_rates (g w : Nat) (h : report «rabbi-levi-b-hayyata» g w) :
    20*w < 50*g ∧ 20*(50-w) > 50*(20-g) := by
  unfold report at h
  omega

theorem equal_loss (g w x : Nat) (h : report «rabbi-levi-b-hayyata» g w) :
    (20*(w+x) = 50*g) ↔ x = 5 := by
  unfold report at h
  omega

end Talmud.WinepressLoss
