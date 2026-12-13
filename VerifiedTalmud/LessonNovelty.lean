import VerifiedTalmud.Catalog

namespace Talmud.LessonNovelty
open Catalog
set_option autoImplicit false

def insight (p : Person) (l a f : Prop) := p=«rav-zera» ∧ ((f → l ∨ a))

theorem aggadah (l a f : Prop) (x : insight «rav-zera» l a f) (y : f) (z : ¬l) : a := by
  unfold insight at *
  grind

theorem unsettled (l f : Prop) : (insight «rav-zera» l True f ∧ insight «rav-zera» l False f) ↔ ¬f ∨ l := by
  unfold insight at *
  grind

end Talmud.LessonNovelty
