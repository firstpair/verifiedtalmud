import VerifiedTalmud.Catalog

namespace Talmud.PriorLicense
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:6:1–2.
MODELING: Huna protects reliance on court permission even before marriage. Compare later arrival of witnesses to captivity with a marriage-only cutoff. -/

def stands (p : Person) (permit : Nat) (witnesses : Nat) := p=«rav-huna» ∧ (permit<witnesses)

theorem criterion (permit : Nat) (witnesses : Nat) (marry : Nat) : stands «rav-huna» permit witnesses ∧ ¬(marry<witnesses) ↔ permit<witnesses ∧ witnesses≤marry := by
  unfold stands at *
  grind

theorem consequence (permit : Nat) (witnesses : Nat) : ¬stands «rav-huna» permit witnesses ∧ stands «rav-huna» permit (witnesses+1) ↔ witnesses=permit := by
  unfold stands at *
  grind

end Talmud.PriorLicense
