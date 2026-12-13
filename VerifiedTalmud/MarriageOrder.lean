import VerifiedTalmud.Catalog

namespace Talmud.MarriageOrder
open Catalog
set_option autoImplicit false

def affinity (p : Person) (m w : Nat) (c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m≠w ∧ (c ↔ m<w))

theorem reversal (m w : Nat) (c : Prop) (h : affinity «rabbi-yochanan-b-napacha» m w c) : affinity «rabbi-yochanan-b-napacha» w m (¬c) ∧ ¬affinity «rabbi-yochanan-b-napacha» w m c := by
  unfold affinity at *
  grind

theorem window (m w x : Nat) (h : affinity «rabbi-yochanan-b-napacha» m w True) (k : affinity «rabbi-yochanan-b-napacha» x w False) : m<x ∧ ¬affinity «rabbi-yochanan-b-napacha» x m True ∧ affinity «rabbi-yochanan-b-napacha» m x True := by
  unfold affinity at *
  grind

end Talmud.MarriageOrder
