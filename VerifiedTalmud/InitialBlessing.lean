import VerifiedTalmud.Catalog

namespace Talmud.InitialBlessing
open Catalog
set_option autoImplicit false

def prevention (p : Person) (l b e : Nat) := p=«rava» ∧ (l≤b ∧ b<e)

theorem necessary (l b e : Nat) (h : prevention «rava» l b e) : l<e ∧ ¬prevention «rava» e b e := by
  unfold prevention at *
  grind

theorem window (l e : Nat) (h : l<e) : prevention «rava» l l e ∧ prevention «rava» l (e-1) e := by
  unfold prevention at *
  grind

end Talmud.InitialBlessing
