import VerifiedTalmud.Catalog

namespace Talmud.NovelPrayer
open Catalog
set_option autoImplicit false

def caution (p : Person) (c f a : Prop) := p=«rav-zera» ∧ (c ∧ f ∧ (a → c))

theorem distinguish (c f a : Prop) (x : caution «rav-zera» c f a) : ¬(f → ¬c) ∧ ¬(¬c ↔ f) := by
  unfold caution at *
  grind

theorem openChoice (c f : Prop) (x : caution «rav-zera» c f False) : caution «rav-zera» c f True ∧ ¬(f → ¬c) := by
  unfold caution at *
  grind

end Talmud.NovelPrayer
