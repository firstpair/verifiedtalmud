import VerifiedTalmud.Catalog

namespace Talmud.PublicSynagogue
open Catalog
set_option autoImplicit false

def sale (p : Person) (c u : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((c → ¬u))

theorem privateSale (c u : Prop) (h : sale «rabbi-shmuel-b-nahmani» c u) (y : c) : ¬u ∧ sale «rabbi-shmuel-b-nahmani» False u := by
  unfold sale at *
  grind

theorem scope (u : Prop) : (sale «rabbi-shmuel-b-nahmani» True u ∧ sale «rabbi-shmuel-b-nahmani» False u) ↔ ¬u := by
  unfold sale at *
  grind

end Talmud.PublicSynagogue
