import VerifiedTalmud.Catalog

namespace Talmud.HaggaiYears
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:3:10.
MODELING: The return from placing the exilarch concerns Haggai. The Hebrew supplies age eighty. Read doubling as total lifespan twice the age on departure. -/

def doubling (p : Person) (age : Nat) (later : Nat) := p=«rabbi-haggai» ∧ age+later=2*age

theorem equalIntervals (age : Nat) (later : Nat) : doubling «rabbi-haggai» age later ↔ later=age := by
  unfold doubling at *
  grind

theorem narrativeTotal (age : Nat) (later : Nat) : age=80 → doubling «rabbi-haggai» age later → age+later=160 := by
  unfold doubling at *
  grind

end Talmud.HaggaiYears
