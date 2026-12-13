import VerifiedTalmud.Catalog

namespace Talmud.TwoExpansions
open Catalog

/- SOURCE: Chagigah 12a:15.
MODELING: Take the world and sea images in Rav's and Reish Lakish's expositions as separate processes that cease expanding at their respective rebukes. In a hypothetical shared timeline, both have begun. No synchrony is assumed. -/

def world (p : Person) (worldEnd : Nat) (tick : Nat) := p=rav ∧ tick<worldEnd

def sea (p : Person) (seaEnd : Nat) (tick : Nat) := p=«rabbi-shimon-b-lakish» ∧ tick<seaEnd

theorem orderFromAsymmetry (worldEnd : Nat) (seaEnd : Nat) (tick : Nat) : sea «rabbi-shimon-b-lakish» seaEnd tick ∧ ¬world rav worldEnd tick ↔ worldEnd≤tick ∧ tick<seaEnd := by
  unfold world sea at *
  grind

theorem noCommonStopImplied (worldEnd : Nat) (seaEnd : Nat) : (¬world rav worldEnd worldEnd ∧ ¬sea «rabbi-shimon-b-lakish» seaEnd worldEnd) ↔ seaEnd≤worldEnd := by
  unfold world sea at *
  grind

end Talmud.TwoExpansions
