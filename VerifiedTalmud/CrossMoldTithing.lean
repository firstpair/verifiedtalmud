import VerifiedTalmud.Catalog

namespace Talmud.CrossMoldTithing
open Catalog
set_option autoImplicit false

def mismatch (a b x y : Prop) := ((x ↔ a ∧ ¬b) ∧ (y ↔ b ∧ ¬a))

theorem eitherWay (a b x y : Prop) (h : mismatch a b x y) : ((x ∨ y) ↔ a≠b) ∧ ¬(x ∧ y) := by
  unfold mismatch at *
  grind

theorem safe (a b x y : Prop) (h : mismatch a b x y) (k : ¬x) (l : a) : b ∧ ¬y := by
  unfold mismatch at *
  grind

end Talmud.CrossMoldTithing
