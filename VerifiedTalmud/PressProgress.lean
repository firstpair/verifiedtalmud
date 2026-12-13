import VerifiedTalmud.Catalog

namespace Talmud.PressProgress
open Catalog
set_option autoImplicit false

def permitted (p : Person) (wine : Prop) (lengthwise crosswise : Nat) :=
  p = «rabbah-b-avuha» ∧ (wine → 0 < lengthwise ∧ 0 < crosswise)

theorem breakthrough (x y : Nat) :
    (¬permitted «rabbah-b-avuha» True x y ∧ permitted «rabbah-b-avuha» True (x+1) y) ↔
    x=0 ∧ 0<y := by
  unfold permitted at *
  grind

theorem totalTooWeak (n : Nat) (h : 2 ≤ n) :
    permitted «rabbah-b-avuha» True 1 (n-1) ∧ ¬permitted «rabbah-b-avuha» True n 0 ∧
    permitted «rabbah-b-avuha» False n 0 := by
  unfold permitted at *
  grind

end Talmud.PressProgress
