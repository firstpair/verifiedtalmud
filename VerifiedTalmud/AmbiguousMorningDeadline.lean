import VerifiedTalmud.Catalog

namespace Talmud.AmbiguousMorningDeadline
open Catalog

/- SOURCE: Berakhot 9a:19–22.
MODELING: Test only the exclusion of a second night by the leftover rule. Compare Eleazar ben Azarya's next morning with Akiva's hypothetical second morning at a positive period. -/

def first (p : Person) (dawn : Nat) (tick : Nat) := p=«rabbi-elazar-b-azaryah» ∧ tick<dawn

def second (p : Person) (dawn : Nat) (period : Nat) (tick : Nat) := p=Person.akiva ∧ tick<dawn+period

theorem extraInterval (dawn : Nat) (period : Nat) (tick : Nat) : second Person.akiva dawn period tick ∧ ¬first «rabbi-elazar-b-azaryah» dawn tick ↔ dawn≤tick ∧ tick<dawn+period := by
  unfold first second at *
  grind

theorem translatedCutoff (dawn : Nat) (period : Nat) (tick : Nat) : first «rabbi-elazar-b-azaryah» dawn tick ↔ second Person.akiva dawn period (tick+period) := by
  unfold first second at *
  grind

end Talmud.AmbiguousMorningDeadline
