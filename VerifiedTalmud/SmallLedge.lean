import VerifiedTalmud.Catalog

namespace Talmud.SmallLedge
open Catalog
set_option autoImplicit false

def exempt (p : Person) (w h : Nat) (e : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (w<4 ∨ h<4) ∧ ¬e

theorem widen (w h d : Nat) : (exempt «rabbi-yochanan-b-napacha» w h False ∧ ¬exempt «rabbi-yochanan-b-napacha» (w+d) h False) ↔ w<4 ∧ 4≤h ∧ 4≤w+d := by
  unfold exempt at *
  grind

theorem swap (w h : Nat) (e : Prop) (x : exempt «rabbi-yochanan-b-napacha» w h e) : exempt «rabbi-yochanan-b-napacha» h w e ∧ ¬exempt «rabbi-yochanan-b-napacha» h w True := by
  unfold exempt at *
  grind

end Talmud.SmallLedge
