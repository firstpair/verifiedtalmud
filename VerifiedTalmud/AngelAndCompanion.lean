import VerifiedTalmud.Catalog

namespace Talmud.AngelAndCompanion
open Catalog

/- SOURCE: Chagigah 13b:4.
MODELING: Combine Eleazar's height reading and the adjacent baraita's comparison conditionally, measuring from the same ground in years of travel. Treat reaching as equality in height, not an astronomical claim. -/

def reaches (p : Person) (angel : Nat) (creatures : Nat) := p=«rabbi-elazar-b-pedat» ∧ angel=creatures

def taller (companion : Nat) (angel : Nat) := angel=companion+500

theorem locationBound (companion : Nat) (angel : Nat) (creatures : Nat) : reaches «rabbi-elazar-b-pedat» angel creatures → taller companion angel → 500≤creatures ∧ companion<creatures := by
  unfold reaches taller at *
  grind

theorem commonGround (companion : Nat) (angel : Nat) (creatures : Nat) : reaches «rabbi-elazar-b-pedat» angel creatures → taller companion angel → ∀ other, creatures=other+500 → other=companion := by
  unfold reaches taller at *
  grind

end Talmud.AngelAndCompanion
