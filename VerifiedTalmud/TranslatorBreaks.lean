import VerifiedTalmud.Catalog

namespace Talmud.TranslatorBreaks
open Catalog

/- SOURCE: Megillah 23b:17.
MODELING: Use nonempty translation groups of one verse each and count pauses between consecutive groups only. -/

def plan (verses : Nat) (groups : Nat) (breaks : Nat) := 3≤verses ∧ groups=verses ∧ groups=breaks+1

theorem minimumBreaks (verses : Nat) (groups : Nat) (breaks : Nat) : plan verses groups breaks → groups≥3 ∧ breaks≥2 := by
  unfold plan at *
  grind

theorem extremalReading (verses : Nat) (groups : Nat) (breaks : Nat) : plan verses groups breaks → (breaks=2 ↔ verses=3) := by
  unfold plan at *
  grind

end Talmud.TranslatorBreaks
