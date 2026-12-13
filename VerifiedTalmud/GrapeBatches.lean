import VerifiedTalmud.Catalog

namespace Talmud.GrapeBatches
open Catalog

/- SOURCE: Pesachim 34b:11–12.
MODELING: Yohanan's grape pressing reports are reconciled either by requiring sub-egg batches throughout or by distinguishing third-degree grapes. Use a positive egg unit and compare size constraints only. -/

def grapeBatches (p : Person) (size : Nat) (egg : Nat) (third : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (size<egg ∨ third)

theorem criterion (size : Nat) (egg : Nat) : grapeBatches «rabbi-yochanan-b-napacha» size egg True ∧ ¬grapeBatches «rabbi-yochanan-b-napacha» size egg False ↔ egg≤size := by
  unfold grapeBatches at *
  grind

theorem consequence (size : Nat) (egg : Nat) (third : Prop) : grapeBatches «rabbi-yochanan-b-napacha» size egg False ∧ ¬grapeBatches «rabbi-yochanan-b-napacha» (size+size) egg third ↔ size<egg ∧ egg≤2*size ∧ ¬third := by
  unfold grapeBatches at *
  grind

end Talmud.GrapeBatches
