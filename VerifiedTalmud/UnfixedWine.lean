import VerifiedTalmud.Catalog

namespace Talmud.UnfixedWine
open Catalog
set_option autoImplicit false

def price (p : Person) (f m : Nat) (u : Prop) := p=«rabbi-haggai» ∧ (f<m ∨ u)

theorem objection (f m : Nat) (h : m<f) (u : Prop) (x : ¬ price «rabbi-haggai» f m u) : ¬u ∧ price «rabbi-haggai» m f u := by
  unfold price at *
  grind

theorem contrast (f m : Nat) (u : Prop) : (price «rabbi-haggai» f m u ∧ ¬ price «rabbi-haggai» m f u) ↔ f<m ∧ ¬u := by
  unfold price at *
  grind

end Talmud.UnfixedWine
