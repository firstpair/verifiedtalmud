import VerifiedTalmud.Catalog

namespace Talmud.ReportedPanels
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 1:1:16.
MODELING: Rav’s individual and Jonah’s joint judgment as observations testing a proposed universal minimum. Count the last pair together. -/

def solo (p : Person) (minimum : Nat) := p=rav ∧ minimum≤1

def joint (p : Person) (minimum : Nat) := p=«rabbi-yonah» ∧ minimum≤2

theorem fitBothReports (minimum : Nat) : 0<minimum → (solo rav minimum ∧ joint «rabbi-yonah» minimum ↔ minimum=1) := by
  unfold solo joint at *
  grind

theorem asymmetricEvidence (minimum : Nat) : joint «rabbi-yonah» minimum ∧ ¬solo rav minimum ↔ minimum=2 := by
  unfold solo joint at *
  grind

end Talmud.ReportedPanels
