import VerifiedTalmud.Catalog

namespace Talmud.TreeMovement
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 2:4:4.
MODELING: Apply Samuel’s four-handbreadth explanation with the surrounding roadway and rest below fixed. Omit equality at ten. Restrict to the tree itself. -/

def valid (p : Person) (height : Nat) (width : Nat) := p=«shmuel-(amora)» ∧ width=4 ∧ height<10

def movable (height : Nat) := height<3

theorem intermediateRange (height : Nat) (width : Nat) : valid «shmuel-(amora)» height width ∧ ¬movable height ↔ width=4 ∧ 3≤height ∧ height≤9 := by
  unfold valid movable at *
  grind

theorem movementLoss (height : Nat) (width : Nat) : valid «shmuel-(amora)» height width → (movable height ∧ ¬movable (height+1) ∧ valid «shmuel-(amora)» (height+1) width ↔ height=2) := by
  unfold valid movable at *
  grind

end Talmud.TreeMovement
