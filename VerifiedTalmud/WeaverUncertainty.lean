import VerifiedTalmud.Catalog

namespace Talmud.WeaverUncertainty
open Catalog
set_option autoImplicit false

def divided (p : Person) (a b n : Nat) := p=«rav-ashi» ∧ ((a≤n ∧ n<b) ∨ (b≤n ∧ n<a))

theorem interval (a b n : Nat) (h : a≤b) : divided «rav-ashi» a b n ↔ a≤n ∧ n<b := by
  unfold divided at *
  grind

theorem sensitivity (a b : Nat) (x : a≠b) : divided «rav-ashi» a b (min a b) ∧ ¬divided «rav-ashi» a b (max a b) := by
  unfold divided at *
  grind

end Talmud.WeaverUncertainty
