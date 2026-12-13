import VerifiedTalmud.Catalog

namespace Talmud.SameDayNotice
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:8:6.
MODELING: Haggai distinguishes the same day from the morrow. Limit elapsed calendar days to these two, regardless of the actual hours involved. -/

def notice (p : Person) (collected : Nat) (heard : Nat) := p=«rabbi-haggai» ∧ heard=collected

theorem windowOfNotice (collected : Nat) (heard : Nat) (delay : Nat) : delay≤1 → heard=collected+delay → (¬notice «rabbi-haggai» collected heard ↔ delay=1) := by
  unfold notice at *
  grind

theorem oneHearingTwoEvents (collected : Nat) (heard : Nat) : heard=collected+1 → ¬notice «rabbi-haggai» collected heard ∧ notice «rabbi-haggai» (collected+1) heard := by
  unfold notice at *
  grind

end Talmud.SameDayNotice
