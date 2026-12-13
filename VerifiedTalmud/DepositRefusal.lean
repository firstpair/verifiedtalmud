import VerifiedTalmud.Catalog

namespace Talmud.DepositRefusal
open Catalog
set_option autoImplicit false

def witnesses (p : Person) (w d e : Prop) := p=«rav-nachman-b-yaakov» ∧ ((¬w → d) ∧ (d → ¬e))

theorem necessary (w d e : Prop) (h : witnesses «rav-nachman-b-yaakov» w d e) (a : e) : w ∧ ¬d := by
  unfold witnesses at *
  grind

theorem limit : witnesses «rav-nachman-b-yaakov» True False False ∧ witnesses «rav-nachman-b-yaakov» True False True := by
  unfold witnesses at *
  grind

end Talmud.DepositRefusal
