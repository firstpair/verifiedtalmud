import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 53b:4-5. Naḥman reports Rabba bar Avuha on possession of an outer versus an inner house.
MODEL: Assume a single qualifying act. Record intention for each house independently.
-/
namespace Talmud.NestedHouseIntent
open Catalog

def outer (v : Person) (inside i o : Prop) :=
  v=«rabbah-b-avuha» ∧ o ∧ (inside → i)
def inner (v : Person) (inside i : Prop) :=
  v=«rabbah-b-avuha» ∧ inside ∧ i

theorem both (s i o : Prop) :
    outer «rabbah-b-avuha» s i o ∧ inner «rabbah-b-avuha» s i ↔ s ∧ i ∧ o := by
  simp [outer,inner]; grind

theorem neither (s i o : Prop) :
    ¬outer «rabbah-b-avuha» s i o ∧ ¬inner «rabbah-b-avuha» s i ↔ ((s→¬i) ∧ (¬s→¬o)) := by
  simp [outer,inner]; grind

end Talmud.NestedHouseIntent
