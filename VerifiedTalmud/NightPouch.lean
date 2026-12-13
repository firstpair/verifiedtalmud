import VerifiedTalmud.Catalog

namespace Talmud.NightPouch
open Catalog
set_option autoImplicit false

def fits (p : Person) (r : Prop) (h u : Nat) := p=«abaye» ∧ 0<h ∧ (r → u≤h)

theorem short (r : Prop) (h u : Nat) (a : 0<h) (b : h<u) : fits «abaye» r h u ↔ ¬r := by
  unfold fits at *
  grind

theorem expand (h u k : Nat) (a : 0<h) : fits «abaye» True (h+k) u ↔ u-h≤k := by
  unfold fits at *
  grind

end Talmud.NightPouch
