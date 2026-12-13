import VerifiedTalmud.Catalog

namespace Talmud.LostDeposit
open Catalog
set_option autoImplicit false

def custody (p : Person) (l n r : Prop) := p=«rava» ∧ ((¬l → n) ∧ (n → r))

theorem recovery (l n r : Prop) (x : custody «rava» l n r) (h : ¬r) : l ∧ ¬n := by
  unfold custody at *
  grind

theorem converse : custody «rava» True True True ∧ custody «rava» True False False := by
  unfold custody at *
  grind

end Talmud.LostDeposit
