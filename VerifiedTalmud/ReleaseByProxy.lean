import VerifiedTalmud.Catalog

namespace Talmud.ReleaseByProxy
open Catalog
set_option autoImplicit false

def route (p : Person) (m r : Prop) := (p=«rabbi-yirmeyah» ∧ ¬m) ∨ (p=«rav-zera» ∧ (¬m ∨ r))

theorem dispute (m r : Prop) : (route «rav-zera» m r ∧ ¬route «rabbi-yirmeyah» m r) ↔ m ∧ r := by
  have distinct : «rav-zera» ≠ «rabbi-yirmeyah» := by decide
  unfold route at *
  grind

theorem limits (m r : Prop) (h : route «rabbi-yirmeyah» m r) : route «rav-zera» m r ∧ ¬route «rav-zera» (¬m) False := by
  have distinct : «rav-zera» ≠ «rabbi-yirmeyah» := by decide
  unfold route at *
  grind

end Talmud.ReleaseByProxy
