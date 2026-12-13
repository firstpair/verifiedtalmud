import VerifiedTalmud.Catalog

namespace Talmud.LongCourtInterval
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 1:8:1.
MODELING: Compare seven years with Elazar ben Azarya's seventy as textual frequency benchmarks. Treat shorter intervals as meeting the same criticism and compare only regularly spaced cases. -/

def short (years : Nat) := years≤7

def long (p : Person) (years : Nat) := p=«rabbi-elazar-b-azaryah» ∧ years≤70

theorem differentFrequencyTests (years : Nat) : long «rabbi-elazar-b-azaryah» years ∧ ¬short years ↔ 7<years ∧ years≤70 := by
  unfold short long at *
  grind

theorem wholeCycles (years : Nat) (cycles : Nat) : years=7*cycles → (¬(long «rabbi-elazar-b-azaryah» years ↔ short years) ↔ 2≤cycles ∧ cycles≤10) := by
  unfold short long at *
  grind

end Talmud.LongCourtInterval
