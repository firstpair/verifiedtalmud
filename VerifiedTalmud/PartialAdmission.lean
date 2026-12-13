import VerifiedTalmud.Catalog

namespace Talmud.PartialAdmission
open Catalog

/- SOURCE: Gittin 51b:7–8.
MODELING: Rabba’s partial acknowledgment scenario, abstracting from statutory minima. The debtor admits an amount short of the full claim. -/

def partialAdmission (p : Person) (claim : Nat) (admitted : Nat) := p=«rabbah-b-nachmani» ∧ (0<admitted ∧ admitted<claim)

theorem criterion (claim : Nat) (admitted : Nat) (h : partialAdmission «rabbah-b-nachmani» claim admitted) (d : Nat) : claim≤admitted+d ↔ claim-admitted≤d := by
  unfold partialAdmission at *
  grind

theorem consequence (claim : Nat) (admitted : Nat) (h : partialAdmission «rabbah-b-nachmani» claim admitted) : ¬partialAdmission «rabbah-b-nachmani» claim (admitted+1) ↔ admitted+1=claim := by
  unfold partialAdmission at *
  grind

end Talmud.PartialAdmission
