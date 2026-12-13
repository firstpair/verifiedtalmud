import VerifiedTalmud.Catalog

namespace Talmud.VisitorsTiming
open Catalog

/- SOURCE: Jerusalem Talmud Peah 3:7:8.
MODELING: The custom illustrated by Hizkiyah’s group, without identifying which ground they relied on. Treat completed days as an earliest-time screen. -/

def available (elapsed : Nat) (sudden : Prop) (close : Prop) := sudden ∨ close ∨ 3≤elapsed

def visit (p : Person) (elapsed : Nat) := p=«rabbi-hizkiyah» ∧ elapsed=3

theorem delayChangesAccess (elapsed : Nat) (sudden : Prop) (close : Prop) : visit «rabbi-hizkiyah» elapsed → (available elapsed sudden close ∧ ¬available (elapsed-1) sudden close ↔ ¬sudden ∧ ¬close) := by
  unfold available visit at *
  grind

theorem timingAlone (elapsed : Nat) (sudden : Prop) (close : Prop) : visit «rabbi-hizkiyah» elapsed → available elapsed sudden close ∧ available elapsed (¬sudden) (¬close) := by
  unfold available visit at *
  grind

end Talmud.VisitorsTiming
