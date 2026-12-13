import VerifiedTalmud.Catalog

namespace Talmud.MajorityCoverage
open Catalog

/- SOURCE: Chullin 45a:7.
MODELING: Elazar’s strict majority test expressed in units of area. Use a nonoverlapping partition of the measured opening. -/

def majority (p : Person) (covered : Nat) (total : Nat) := p=«rabbi-elazar-b-pedat» ∧ 2*covered>total

def partitionRule (covered : Nat) (uncovered : Nat) (total : Nat) := total=covered+uncovered

theorem complementComparison (covered : Nat) (uncovered : Nat) (total : Nat) : partitionRule covered uncovered total → (majority «rabbi-elazar-b-pedat» covered total ↔ uncovered<covered) := by
  unfold majority partitionRule at *
  grind

theorem exactTransition (covered : Nat) (uncovered : Nat) (total : Nat) : partitionRule covered uncovered total → (¬majority «rabbi-elazar-b-pedat» covered total ∧ majority «rabbi-elazar-b-pedat» (covered+1) total ↔ uncovered=covered ∨ uncovered=covered+1) := by
  unfold majority partitionRule at *
  grind

end Talmud.MajorityCoverage
