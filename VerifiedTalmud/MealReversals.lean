import VerifiedTalmud.Catalog

namespace Talmud.MealReversals
open Catalog
set_option autoImplicit false

def order (w m f s : Nat) := (w<m ∧ s<f ∨ m<w ∧ f<s)

theorem reversal (w m f s : Nat) (h : order w m f s) : (w<m ↔ f>s) ∧ (m<w ↔ f<s) := by
  unfold order at *
  grind

theorem uniform (w m f s : Nat) (h : w<m) (d : f<s) : ¬ order w m f s ∧ order w m s f := by
  unfold order at *
  grind

end Talmud.MealReversals
