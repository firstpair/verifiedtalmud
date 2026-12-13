import VerifiedTalmud.Catalog

namespace Talmud.CarriersOutside
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:6:5.
MODELING: Test the divided carrier example against an all-at-once reading of Eleazar's question. Use the outward crossing only, and distinct exit times. No inference about the return. -/

def anyExit (p : Person) (firstExit : Nat) (tick : Nat) := p=«rabbi-elazar-b-pedat» ∧ firstExit≤tick

def allExit (lastExit : Nat) (tick : Nat) := lastExit≤tick

theorem separationWindow (firstExit : Nat) (lastExit : Nat) (tick : Nat) : anyExit «rabbi-elazar-b-pedat» firstExit tick ∧ ¬allExit lastExit tick ↔ firstExit≤tick ∧ tick<lastExit := by
  unfold anyExit allExit at *
  grind

theorem delayedDeparture (firstExit : Nat) (lastExit : Nat) (tick : Nat) : allExit lastExit tick → firstExit≤lastExit → ∀ n, tick<lastExit+n → anyExit «rabbi-elazar-b-pedat» firstExit tick ∧ ¬allExit (lastExit+n) tick := by
  unfold anyExit allExit at *
  grind

end Talmud.CarriersOutside
