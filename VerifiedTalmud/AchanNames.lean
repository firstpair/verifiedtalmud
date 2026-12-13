import VerifiedTalmud.Catalog

namespace Talmud.AchanNames
open Catalog
set_option autoImplicit false

def identification (p : Person) (z h : Prop) := p=«rabbi-yehoshua-b-levi» ∧ z ∨ p=«rabbi-shmuel-b-nahmani» ∧ h

theorem separate (z h : Prop) (k : ¬(z ∧ h)) : ¬(identification «rabbi-yehoshua-b-levi» z h ∧ identification «rabbi-shmuel-b-nahmani» z h) := by
  have distinct : «rabbi-yehoshua-b-levi» ≠ «rabbi-shmuel-b-nahmani» := by decide
  unfold identification at *
  grind

theorem common (z h : Prop) (x : identification «rabbi-yehoshua-b-levi» z h ∨ identification «rabbi-shmuel-b-nahmani» z h) (w : Prop) (a : z → w) (b : h → w) : w := by
  have distinct : «rabbi-yehoshua-b-levi» ≠ «rabbi-shmuel-b-nahmani» := by decide
  unfold identification at *
  grind

end Talmud.AchanNames
