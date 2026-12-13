import VerifiedTalmud.Catalog

namespace Talmud.RoseVintage
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 7:2:7.
MODELING: Zeira in the original, Yose in English. Distinguish two adjacent oil vintages rather than attributing the two conditions to Johanan. -/

def pairing (p : Person) (rose : Nat) (oil : Nat) := p=«rav-zera» ∧ rose=7 ∧ (oil=6 ∨ oil=8)

theorem relativeAge (rose : Nat) (oil : Nat) : pairing «rav-zera» rose oil → (oil<rose ↔ oil=6) := by
  unfold pairing at *
  grind

theorem reversal (rose : Nat) (oil : Nat) : pairing «rav-zera» rose oil → oil<rose → (pairing «rav-zera» rose (oil+2) ∧ ¬pairing «rav-zera» rose (oil+1)) := by
  unfold pairing at *
  grind

end Talmud.RoseVintage
