import VerifiedTalmud.Catalog
/-! Chagigah 6a:2–7. DISPUTE: the ability to ride and the ability
to walk holding a hand. MODEL: an exceptional concern about weakness
can suppress the observed journey under either prediction. This
does not assign a school to Hannah or infer an exemption from absence. -/
namespace Talmud.HannahJourney
open Catalog

def trip (mother child : Person) (rideRule ride walk concern : Bool) :=
  mother = «hannah» ∧ child = «samuel-(prophet)» ∧ concern=false ∧ (if rideRule then ride else walk) = true

theorem confounded (r w : Bool) :
    ¬ trip «hannah» «samuel-(prophet)» true r w true ∧ ¬ trip «hannah» «samuel-(prophet)» false r w true := by
  simp [trip]

theorem separating (r w c : Bool) :
    (¬ (trip «hannah» «samuel-(prophet)» true r w c ↔ trip «hannah» «samuel-(prophet)» false r w c)) ↔ c=false ∧ r≠w := by
  cases c <;> cases r <;> cases w <;> simp [trip]

theorem inference (walk c : Bool) :
    ¬ trip «hannah» «samuel-(prophet)» true true walk c ↔ c=true := by
  cases c <;> simp [trip]

theorem ambiguous (c : Bool) :
    (¬ trip «hannah» «samuel-(prophet)» true true false c ∧ ¬ trip «hannah» «samuel-(prophet)» false true false c) ↔ c=true := by
  cases c <;> simp [trip]

structure Capacity where
  adultNow : Bool
  adultLater : Bool

def education (speaker : Person) (s : Capacity) := speaker = «abaye» ∧ s.adultNow=true

theorem postponement (s : Capacity) :
    (¬ education «abaye» s ∧ s.adultLater=true) ↔ s.adultNow=false ∧ s.adultLater=true := by
  simp [education]

theorem stability (s t : Capacity) :
    (education «abaye» s ↔ education «abaye» t) ↔ s.adultNow=t.adultNow := by
  simp [education]

end Talmud.HannahJourney
