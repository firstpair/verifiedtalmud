import VerifiedTalmud.Catalog

namespace Talmud.GinaiAssurance
open Catalog
set_option autoImplicit false

def promise (p : Person) (k a s h : Prop) := p=«rabbi-pinchas-b-yair» ∧ ((k ∧ a ∧ s → ¬h))

theorem limit (k a s h : Prop) (x : promise «rabbi-pinchas-b-yair» k a s h) (y : s) (z : h) : ¬k ∨ ¬a := by
  unfold promise at *
  grind

theorem converse (k a : Prop) : promise «rabbi-pinchas-b-yair» k a True False ∧ (promise «rabbi-pinchas-b-yair» k a True True ↔ ¬(k ∧ a)) := by
  unfold promise at *
  grind

end Talmud.GinaiAssurance
