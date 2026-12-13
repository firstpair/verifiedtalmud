import VerifiedTalmud.Catalog

namespace Talmud.TarfonCeiling
open Catalog
set_option autoImplicit false

def assessment (p : Person) (privateLoss publicLoss : Nat) :=
  publicLoss + if p = «rabbi-tarfon» then 2*privateLoss else privateLoss

theorem gap (a b : Nat) (q : Person) (h : q ≠ «rabbi-tarfon») :
    assessment «rabbi-tarfon» a b - assessment q a b = a := by
  unfold assessment at *
  grind

theorem reconstruct (a b x y : Nat) (q : Person) (h : q ≠ «rabbi-tarfon»)
    (t : assessment «rabbi-tarfon» a b = x) (r : assessment q a b = y) :
    a = x-y ∧ b = 2*y-x ∧ y ≤ x ∧ x ≤ 2*y := by
  unfold assessment at *
  grind

end Talmud.TarfonCeiling
