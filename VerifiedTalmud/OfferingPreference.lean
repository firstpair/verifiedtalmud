import VerifiedTalmud.Catalog

namespace Talmud.OfferingPreference
open Catalog
set_option autoImplicit false

def precedes (p : Person) (g : Prop) (x y : Nat) := p=«abaye» ∧ ((g ∧ x<y) ∨ (¬g ∧ y<x))

theorem recover (g : Prop) (x y : Nat) (h : precedes «abaye» g x y) : x≠y ∧ (g ↔ x<y) := by
  unfold precedes at *
  grind

theorem reversal (g : Prop) (x y : Nat) (h : precedes «abaye» g x y) : precedes «abaye» (¬g) y x ∧ ¬precedes «abaye» (¬g) x y := by
  unfold precedes at *
  grind

end Talmud.OfferingPreference
