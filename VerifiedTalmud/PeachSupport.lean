import VerifiedTalmud.Catalog

namespace Talmud.PeachSupport
open Catalog
set_option autoImplicit false

def support (p : Person) (u t v : Nat) := p=«rabbi-chiyya» ∧ (u≤t ∧ t<v)

theorem duration (u t v : Nat) (x : support «rabbi-chiyya» u t v) : 0<v-t ∧ v-t≤v-u := by
  unfold support at *
  grind

theorem cover (u t v x : Nat) (h : support «rabbi-chiyya» u t v) (y : t≤x) : ¬support «rabbi-chiyya» u x v ↔ v-t≤x-t := by
  unfold support at *
  grind

end Talmud.PeachSupport
