import VerifiedTalmud.Catalog

namespace Talmud.ContestedOath
open Catalog
set_option autoImplicit false

def discredited (p : Person) (court contradicted : Prop) (disputed later : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ court ∧ contradicted ∧ disputed = later

theorem local_only (c w : Prop) (i j : Nat) (h : discredited «rabbi-yochanan-b-napacha» c w i j) :
    ∀ k, discredited «rabbi-yochanan-b-napacha» c w i k ↔ k=j := by
  unfold discredited at *
  grind

theorem abahu (w : Prop) (i j : Nat) :
    discredited «rabbi-yochanan-b-napacha» True w i j ∧ ¬discredited «rabbi-yochanan-b-napacha» False w i j ↔ w ∧ i=j := by
  simp [discredited]

end Talmud.ContestedOath
