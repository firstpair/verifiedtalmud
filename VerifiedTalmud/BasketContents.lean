import VerifiedTalmud.Catalog

namespace Talmud.BasketContents
open Catalog
set_option autoImplicit false

def readings (p : Person) (b f a : Prop) := p=«rav-zera» ∧ ((b → f) ∧ (f → a))

theorem discord (b f a : Prop) (h : readings «rav-zera» b f a) : ((b ↔ a) ↔ ((b ↔ f) ∧ (f ↔ a))) := by
  unfold readings at *
  grind

theorem which (b f a : Prop) (h : readings «rav-zera» b f a) (s : ¬(a ↔ b)) : (¬(b ↔ f) ↔ f) ∧ (¬(f ↔ a) ↔ ¬f) := by
  unfold readings at *
  grind

end Talmud.BasketContents
