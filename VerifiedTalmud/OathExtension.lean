import VerifiedTalmud.Catalog

namespace Talmud.OathExtension
open Catalog
set_option autoImplicit false

def extensionOath (p : Person) (h f a : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((h ∧ f → a) ∧ (a → f))

theorem limit (h f a : Prop) (x : extensionOath «rabbi-yishmael-b-elisha» h f a) (q : ¬a) : ¬f ∨ ¬h := by
  unfold extensionOath at *
  grind

theorem neutral (h f : Prop) : (extensionOath «rabbi-yishmael-b-elisha» h f True ∧ extensionOath «rabbi-yishmael-b-elisha» h f False) ↔ ¬h ∧ f := by
  unfold extensionOath at *
  grind

end Talmud.OathExtension
