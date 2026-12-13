import VerifiedTalmud.Catalog

namespace Talmud.DoubleLanding
open Catalog
set_option autoImplicit false

def landing (p : Person) (w a b t : Prop) := p=«rav-ashi» ∧ ((w → a ∧ b) ∧ (¬w → ¬(a ∧ b)) ∧ (t → a ∧ b))

theorem necessary (w a b t : Prop) (x : landing «rav-ashi» w a b t) (q : t) : w ∧ (a ↔ b) := by
  unfold landing at *
  grind

theorem insufficient (w a b : Prop) : (landing «rav-ashi» w a b True ∧ landing «rav-ashi» w a b False) ↔ w ∧ a ∧ b := by
  unfold landing at *
  grind

end Talmud.DoubleLanding
