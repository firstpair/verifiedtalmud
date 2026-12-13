import VerifiedTalmud.Catalog

namespace Talmud.DegreeFive
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 5:2:9.
MODELING: Use Levi’s account as transmitted. Start from first degree, adding one degree per link, with no fifth degree recognized for holy food. -/

def chain (p : Person) (links : Nat) (degree : Nat) := p=«rabbi-levi» ∧ degree=1+links

def recognized (degree : Nat) := degree≤4

theorem lastLink (links : Nat) (degree : Nat) : chain «rabbi-levi» links degree → (recognized degree ∧ ¬recognized (degree+1) ↔ links=3) := by
  unfold chain recognized at *
  grind

theorem fifthQuestion (links : Nat) (degree : Nat) : chain «rabbi-levi» links degree → links=4 → degree=5 ∧ ¬recognized degree := by
  unfold chain recognized at *
  grind

end Talmud.DegreeFive
