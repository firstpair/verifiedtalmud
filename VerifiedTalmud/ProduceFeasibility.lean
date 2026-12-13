import VerifiedTalmud.Catalog

namespace Talmud.ProduceFeasibility
open Catalog
set_option autoImplicit false

def produce (f a b : Prop) := ((f → b) ∧ (a → ¬f))

theorem exception (f a b : Prop) (x : produce f a b) (y : ¬b) : ¬f ∧ ¬produce True a b := by
  unfold produce at *
  grind

theorem limit (f a : Prop) (x : a) : (produce f a False ∧ produce f a True) ↔ ¬f := by
  unfold produce at *
  grind

end Talmud.ProduceFeasibility
