import VerifiedTalmud.Catalog

namespace Talmud.CongregationalResponses
open Catalog
set_option autoImplicit false

def covers (p : Person) (u v x y : Prop) := p=«rabbi-chiyya-b-abba» ∧ ((u ∨ x) ∧ (v ∨ y))

theorem sharing (x y : Prop) : covers «rabbi-chiyya-b-abba» True False x y ∧ covers «rabbi-chiyya-b-abba» False True y x ↔ y := by
  unfold covers at *
  grind

theorem asymmetry (x y : Prop) (h : covers «rabbi-chiyya-b-abba» False False x y) : covers «rabbi-chiyya-b-abba» True False False y ∧ ¬(covers «rabbi-chiyya-b-abba» False True False y) := by
  unfold covers at *
  grind

end Talmud.CongregationalResponses
