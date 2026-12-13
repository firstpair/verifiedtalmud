import VerifiedTalmud.Catalog

namespace Talmud.ShardLeak
open Catalog
set_option autoImplicit false

def lost (p : Person) (s e i : Prop) := p=«mar-zutra-b-rav-nachman» ∧ (i ∨ s ∧ e)

theorem gap (e i : Prop) : lost «mar-zutra-b-rav-nachman» True e i ∧ ¬lost «mar-zutra-b-rav-nachman» False e i ↔ e ∧ ¬i := by
  unfold lost at *
  grind

theorem entry (s e i : Prop) (a : i → e) (h : lost «mar-zutra-b-rav-nachman» s e i) : e ∧ (¬s → i) ∧ (¬i → s) := by
  unfold lost at *
  grind

end Talmud.ShardLeak
