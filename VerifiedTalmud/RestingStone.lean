import VerifiedTalmud.Catalog

namespace Talmud.RestingStone
open Catalog
set_option autoImplicit false

def liftFirst (p : Person) (f a : Prop) := p=«rav» ∧ f ∧ a

theorem separate (f a : Prop) : ¬(liftFirst «rav» f a ↔ liftFirst «rav» f (¬a)) ↔ f := by
  unfold liftFirst at *
  grind

theorem deduce (f a : Prop) (h : ¬liftFirst «rav» f a) (x : a) : ¬f ∧ ¬liftFirst «rav» f False := by
  unfold liftFirst at *
  grind

end Talmud.RestingStone
