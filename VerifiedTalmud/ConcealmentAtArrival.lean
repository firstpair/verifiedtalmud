import VerifiedTalmud.Catalog

namespace Talmud.ConcealmentAtArrival
open Catalog

/- SOURCE: Pesachim 51a:9.
MODELING: Rabbah bar bar Hana's practice and his response to visitors are distinct. Assume he began before their arrival and hid the item on seeing them, modeling immediate recognition. Departure is hypothetical. -/

def event (p : Person) (eating : Nat) (arrival : Nat) (covered : Nat) := p=«rabbah-bar-bar-chanah» ∧ eating<arrival ∧ covered=arrival

theorem intervalAsymmetry (eating : Nat) (arrival : Nat) (covered : Nat) : event «rabbah-bar-bar-chanah» eating arrival covered → 0<covered-eating ∧ ¬∃ t : Nat, arrival≤t ∧ t<covered := by
  unfold event at *
  grind

theorem whatAbsenceOfDisplayCannotProve (eating : Nat) (arrival : Nat) (covered : Nat) (departure : Nat) : event «rabbah-bar-bar-chanah» eating arrival covered → arrival<departure → (∀ t : Nat, arrival≤t → t<departure → covered≤t) ∧ eating<covered := by
  unfold event at *
  grind

end Talmud.ConcealmentAtArrival
