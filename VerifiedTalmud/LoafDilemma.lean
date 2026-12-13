import VerifiedTalmud.Catalog

namespace Talmud.LoafDilemma
open Catalog
set_option autoImplicit false

def loaf (p : Person) (e v x : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((e ∧ v → x) ∧ (¬e → x))

theorem dilemma (e v x : Prop) (h : loaf «rabbi-yochanan-b-napacha» e v x) (q : v) : x ∧ ¬loaf «rabbi-yochanan-b-napacha» (¬e) v False := by
  unfold loaf at *
  grind

theorem release (e v : Prop) : (loaf «rabbi-yochanan-b-napacha» e v False ↔ e ∧ ¬v) := by
  unfold loaf at *
  grind

end Talmud.LoafDilemma
