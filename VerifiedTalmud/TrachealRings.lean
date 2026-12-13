import VerifiedTalmud.Catalog

namespace Talmud.TrachealRings
open Catalog
set_option autoImplicit false

def remnant (p : Person) (a b t : Nat) := (p=«rav» ∧ t≤a ∧ t≤b) ∨ (p=«rabbi-yochanan-b-napacha» ∧ a>0 ∧ b>0)

theorem implies (a b t : Nat) (k : 0<t) (h : remnant «rav» a b t) : remnant «rabbi-yochanan-b-napacha» a b t ∧ t+t≤a+b := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold remnant at *
  grind

theorem difference (a b t : Nat) : (remnant «rabbi-yochanan-b-napacha» a b t ∧ ¬remnant «rav» a b t) ↔ 0<a ∧ 0<b ∧ (a<t ∨ b<t) := by
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold remnant at *
  grind

end Talmud.TrachealRings
