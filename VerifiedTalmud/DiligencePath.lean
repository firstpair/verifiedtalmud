import VerifiedTalmud.Catalog

namespace Talmud.DiligencePath
open Catalog
set_option autoImplicit false

def progress (speaker : Person) (d c p h u f t s r e : Prop) := speaker=«rabbi-pinchas-b-yair» ∧ ((d → c) ∧ (c → p) ∧ (p → h) ∧ (h → u) ∧ (u → f) ∧ (f → t) ∧ (t → s) ∧ (s → r) ∧ (r → e))

theorem forward (d c p h u f t s r e : Prop) (x : progress «rabbi-pinchas-b-yair» d c p h u f t s r e) (a : d) : f ∧ s ∧ e := by
  unfold progress at *
  grind

theorem interrupted (d c p h u f t s r e : Prop) (x : progress «rabbi-pinchas-b-yair» d c p h u f t s r e) (b : ¬s) : ¬d ∧ ¬u ∧ ¬t := by
  unfold progress at *
  grind

end Talmud.DiligencePath
