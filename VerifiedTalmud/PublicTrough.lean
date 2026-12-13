import VerifiedTalmud.Catalog

namespace Talmud.PublicTrough
open Catalog
set_option autoImplicit false

def trough (p : Person) (h w : Nat) (e : Prop) := p=«abaye» ∧ h=10 ∧ w=4 ∧ e

theorem recover (h w : Nat) (e : Prop) (a : trough «abaye» h w e) : h+w=14 ∧ h-w=6 ∧ ¬trough «abaye» w h e := by
  unfold trough at *
  grind

theorem fit (h w : Nat) (e : Prop) (x : h+w=14) (a : e) : trough «abaye» h w e ↔ 10≤h ∧ 4≤w := by
  unfold trough at *
  grind

end Talmud.PublicTrough
