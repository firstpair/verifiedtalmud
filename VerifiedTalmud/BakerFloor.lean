import VerifiedTalmud.Catalog

namespace Talmud.BakerFloor
open Catalog

/- SOURCE: Bava Batra 20b:8–11.
MODELING: Abaye separates the domestic and professional standards for plaster thickness measured in handbreadths. Hold other installation conditions fixed, without drawing conclusions on compensation. -/

def oven (p : Person) (thickness : Nat) := p=abaye ∧ 4≤thickness

def bakerStove (p : Person) (thickness : Nat) := p=abaye ∧ 3≤thickness

def homeOven (thickness : Nat) := 3≤thickness

def homeStove (thickness : Nat) := 1≤thickness

theorem singleIntermediatePoint (thickness : Nat) : homeOven thickness ∧ bakerStove abaye thickness ∧ ¬oven abaye thickness ↔ thickness=3 := by
  unfold oven bakerStove homeOven at *
  grind

theorem unequalUpgrades (thickness : Nat) : (homeOven thickness → oven abaye (thickness+1)) ∧ ((homeStove thickness ∧ ¬bakerStove abaye (thickness+1)) ↔ thickness=1) := by
  unfold oven bakerStove homeOven homeStove at *
  grind

end Talmud.BakerFloor
