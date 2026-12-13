import VerifiedTalmud.Catalog

namespace Talmud.MustardReason
open Catalog
set_option autoImplicit false

def consistent (p : Person) (e w s : Prop) := p=«rav-chisda» ∧ ((e → s) ∧ (w → ¬s))

theorem challenge (e w s : Prop) (x : consistent «rav-chisda» e w s) : ¬(e ∧ w) ∧ (e → ¬w) := by
  unfold consistent at *
  grind

theorem remove (e w : Prop) : (consistent «rav-chisda» e w True ∨ consistent «rav-chisda» e w False) ↔ ¬(e ∧ w) := by
  unfold consistent at *
  grind

end Talmud.MustardReason
