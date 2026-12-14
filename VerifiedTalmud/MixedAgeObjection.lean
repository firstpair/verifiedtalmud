import VerifiedTalmud.Catalog

namespace Talmud.MixedAgeObjection
open Catalog
set_option autoImplicit false

def attempt (p : Person) (m c f : Prop) := p=«rabbi-meir» ∧ ((m → ¬f) ∧ (c → f))

theorem failure (m c f : Prop) (h : attempt «rabbi-meir» m c f) (k : m) : ¬c ∧ ¬f := by
  unfold attempt at *
  grind

theorem singleEvent (m c f : Prop) (h : attempt «rabbi-meir» m c f) (k : c) (a : Prop) (l : a → m) : ¬a ∧ ¬m := by
  unfold attempt at *
  grind

end Talmud.MixedAgeObjection
