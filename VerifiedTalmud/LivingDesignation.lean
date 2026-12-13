import VerifiedTalmud.Catalog

namespace Talmud.LivingDesignation
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 1:4:3–4.
MODELING: Test the reconciliation of Eliezer's verbal designation in the produce case with the stricter movement condition for living things. Compare those two stated minimum tests under a common declaration. -/

def produce (p : Person) (declared : Prop) := p=Person.eliezer ∧ declared

def qualified (living : Prop) (moved : Prop) (declared : Prop) := declared ∧ (living → moved)

theorem domainOfConflict (living : Prop) (moved : Prop) (declared : Prop) : produce Person.eliezer declared ∧ ¬qualified living moved declared ↔ declared ∧ living ∧ ¬moved := by
  unfold produce qualified at *
  grind

theorem holdingMovementFixed (living : Prop) (moved : Prop) (declared : Prop) : moved → (qualified living moved declared ↔ produce Person.eliezer declared) := by
  unfold produce qualified at *
  grind

end Talmud.LivingDesignation
