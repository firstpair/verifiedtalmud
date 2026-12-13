import VerifiedTalmud.Catalog

namespace Talmud.HiddenLineage
open Catalog
set_option autoImplicit false

def reticence (p : Person) (k i u : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (k ∧ ¬i ∧ ¬u)

theorem knowledge (k i u : Prop) (h : reticence «rabbi-yochanan-b-napacha» k i u) : ¬(k → i) ∧ ¬(k → u) := by
  unfold reticence at *
  grind

theorem secrecy (k i u : Prop) (h : reticence «rabbi-yochanan-b-napacha» k i u) (f : Prop → Prop) (x : f i ↔ u) : ¬(f i ↔ k) := by
  unfold reticence at *
  grind

end Talmud.HiddenLineage
