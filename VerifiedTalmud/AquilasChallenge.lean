import VerifiedTalmud.Catalog

namespace Talmud.AquilasChallenge
open Catalog
set_option autoImplicit false

def comparison (p : Person) (a b u v : Prop) := p=«aquilas» ∧ ((a → u) ∧ (b → v))

theorem inference (a b u v : Prop) (x : comparison «aquilas» a b u v) (h : a) (k : ¬v) : u ∧ ¬b := by
  unfold comparison at *
  grind

theorem limit (u v : Prop) (x : u) (y : ¬v) : ¬ comparison «aquilas» True True u v ∧ comparison «aquilas» True False u v ∧ comparison «aquilas» False False u v := by
  unfold comparison at *
  grind

end Talmud.AquilasChallenge
