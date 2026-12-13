import VerifiedTalmud.Catalog

namespace Talmud.BenedictionTransfer
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b x y : Prop) := p=«rabbi-yonatan» ∧ ((a → x) ∧ (b → y))

theorem complete (a b x y : Prop) (h : transfer «rabbi-yonatan» a b x y) (i : a) (j : b) : x ∧ y ∧ ¬(¬x ∨ ¬y) := by
  unfold transfer at *
  grind

theorem missing (a b x y : Prop) (h : transfer «rabbi-yonatan» a b x y) (v : ¬x ∨ ¬y) : ¬a ∨ ¬b := by
  unfold transfer at *
  grind

end Talmud.BenedictionTransfer
