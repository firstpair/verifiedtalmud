import VerifiedTalmud.Catalog

namespace Talmud.LineageDistinctions
open Catalog
set_option autoImplicit false

def model (p : Person) (m k f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((k ↔ m) ∧ (f → k))

theorem limit (m k f : Prop) (x : model «rabbi-yochanan-b-napacha» m k f) (h : m) : k ∧ model «rabbi-yochanan-b-napacha» m k False ∧ model «rabbi-yochanan-b-napacha» m k True := by
  unfold model at *
  grind

theorem direction (m k f : Prop) (x : model «rabbi-yochanan-b-napacha» m k f) (y : ¬m) : ¬k ∧ ¬f := by
  unfold model at *
  grind

end Talmud.LineageDistinctions
