import VerifiedTalmud.Catalog

namespace Talmud.IlfaReturnOrder
open Catalog

/- SOURCE: Taanit 21a:4.
MODELING: Read Yohanan's appointment as between his own return and Ilfa's eventual arrival, allowing coincidence with either endpoint. No claim of causation. -/

def sequence (p : Person) (returnY : Nat) (appointment : Nat) (returnI : Nat) := p=«rabbi-yochanan-b-napacha» ∧ returnY≤appointment ∧ appointment≤returnI

def late (p : Person) (returnY : Nat) (returnI : Nat) := p=«ilfa» ∧ returnY<returnI

theorem decomposingTheDelay (returnY : Nat) (appointment : Nat) (returnI : Nat) : sequence «rabbi-yochanan-b-napacha» returnY appointment returnI → returnI-returnY=appointment-returnY+(returnI-appointment) := by
  unfold sequence at *
  grind

theorem atLeastOneStrictGap (returnY : Nat) (appointment : Nat) (returnI : Nat) : sequence «rabbi-yochanan-b-napacha» returnY appointment returnI → late «ilfa» returnY returnI → (returnY<appointment ∨ appointment<returnI) ∧ (returnY≠appointment → appointment≠returnI → returnY+2≤returnI) := by
  unfold sequence late at *
  grind

end Talmud.IlfaReturnOrder
