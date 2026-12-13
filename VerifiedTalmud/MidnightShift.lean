import VerifiedTalmud.Catalog

namespace Talmud.MidnightShift
open Catalog

/- SOURCE: Berakhot 3b:20–22.
MODELING: In Ashi's account of David distinguish the period of Torah from the subsequent songs. Number time from nightfall, assigning the boundary to the second period. -/

def study (p : Person) (tick : Nat) (midpoint : Nat) := p=«rav-ashi» ∧ tick<midpoint

def songs (p : Person) (tick : Nat) (midpoint : Nat) := p=«king-david» ∧ midpoint≤tick

theorem uniqueTransition (tick : Nat) (midpoint : Nat) (span : Nat) : study «rav-ashi» tick midpoint → (songs «king-david» (tick+span) midpoint ↔ midpoint-tick≤span) := by
  unfold study songs at *
  grind

theorem noReturnThatNight (tick : Nat) (midpoint : Nat) (span : Nat) : songs «king-david» tick midpoint → ¬study «rav-ashi» (tick+span) midpoint := by
  unfold study songs at *
  grind

end Talmud.MidnightShift
