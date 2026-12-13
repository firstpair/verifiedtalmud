import VerifiedTalmud.Catalog

namespace Talmud.CarobCondition
open Catalog
set_option autoImplicit false

def garment (p : Person) (d l c : Prop) := p=«rav-zera» ∧ (d ∨ l ∨ c)

theorem linen (d c : Prop) : (garment «rav-zera» d True c ∧ ¬garment «rav-zera» d False c) ↔ ¬d ∧ ¬c := by
  unfold garment at *
  grind

theorem exchange (d l c : Prop) : (garment «rav-zera» d l c ↔ garment «rav-zera» l d c) ∧ (garment «rav-zera» d l c ↔ garment «rav-zera» (d ∨ l) False c) := by
  unfold garment at *
  grind

end Talmud.CarobCondition
