import VerifiedTalmud.Catalog

namespace Talmud.RespectAndCare
open Catalog
set_option autoImplicit false

def duties (s t c f : Prop) := (¬s ∧ ¬t ∧ ¬c ∧ f)

theorem separate (s t c : Prop) : ¬duties s t c False := by
  unfold duties at *
  grind

theorem failure (s t c f : Prop) (h : f) : ¬duties s t c f ↔ (s ∨ t ∨ c) := by
  unfold duties at *
  grind

end Talmud.RespectAndCare
