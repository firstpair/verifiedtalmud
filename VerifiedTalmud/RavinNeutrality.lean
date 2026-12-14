import VerifiedTalmud.Catalog

namespace Talmud.RavinNeutrality
open Catalog
set_option autoImplicit false

def possibilities (p : Person) (s r : Prop) := p=«ravin» ∧ (¬(s ∧ r))

theorem neutral : possibilities «ravin» False False ∧ possibilities «ravin» True False ∧ ¬possibilities «ravin» True True := by
  unfold possibilities at *
  grind

theorem assumption (s r : Prop) (x : possibilities «ravin» s r) : ((¬r → s) ↔ (s ∨ r)) ∧ (s → ¬r) := by
  unfold possibilities at *
  grind

end Talmud.RavinNeutrality
