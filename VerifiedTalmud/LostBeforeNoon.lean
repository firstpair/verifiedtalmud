import VerifiedTalmud.Catalog

namespace Talmud.LostBeforeNoon
open Catalog

/- SOURCE: Pesachim 97a:9.
MODELING: Test the recovery-before-noon example compared with Rava’s nighttime loss. Require both disappearance and recovery strictly before the relevant time. -/

def lostBeforeNoon (p : Person) (lost : Nat) (found : Nat) (noon : Nat) := p=rava ∧ (lost≤found ∧ lost<noon ∧ found<noon)

theorem criterion (lost : Nat) (found : Nat) (noon : Nat) (h : lost≤found) : lostBeforeNoon rava lost found noon ↔ found<noon := by
  unfold lostBeforeNoon at *
  grind

theorem consequence (lost : Nat) (found : Nat) (noon : Nat) (h : lostBeforeNoon rava lost found noon) (d : Nat) : ¬lostBeforeNoon rava lost (found+d) noon ↔ noon-found≤d := by
  unfold lostBeforeNoon at *
  grind

end Talmud.LostBeforeNoon
