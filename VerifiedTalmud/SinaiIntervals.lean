import VerifiedTalmud.Catalog

namespace Talmud.SinaiIntervals
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:3:2.
MODELING: Compare numbers of periods for later generations, separately from the reported Sinai cases. No choice between the endpoints assigned. -/

def endpoints (p : Person) (count : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (count=4 ∨ count=6)

def fixed (p : Person) (count : Nat) := p=Person.akiva ∧ count=5

theorem noCommonCount (count : Nat) : endpoints «rabbi-yochanan-b-napacha» count → ¬fixed Person.akiva count := by
  unfold endpoints fixed at *
  grind

theorem midpointRelation (count : Nat) (other : Nat) : endpoints «rabbi-yochanan-b-napacha» count → endpoints «rabbi-yochanan-b-napacha» other → count≠other → count+other=2*5 ∧ fixed Person.akiva 5 := by
  unfold endpoints fixed at *
  grind

end Talmud.SinaiIntervals
