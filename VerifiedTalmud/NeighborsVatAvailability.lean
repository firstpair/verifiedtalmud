import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 4:2:7. Eliezer allows a return to the neighbor’s vat where the Sages do not. The cases with one or two vats of one’s own are common ground.
MODEL: Model access to a second vat for return alone. The neighboring vat is assumed suitable and the first owned vat is fixed.
-/
namespace Talmud.NeighborsVatAvailability
open Catalog

def test (v : Person) (sages ownSecond neighboring : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (ownSecond ∨ neighboring ∧ ¬sages)

theorem criterion (o n : Prop) :
    test «rabbi-eliezer-b-hyrcanus» False o n ∧ ¬test «rabbi-eliezer-b-hyrcanus» True o n ↔ ¬o ∧ n := by
  simp [test] at * <;> grind

theorem boundary (o : Prop) :
    (∀ n : Prop, test «rabbi-eliezer-b-hyrcanus» False o n ↔ test «rabbi-eliezer-b-hyrcanus» True o n) ↔ o := by
  constructor
  · intro h
    simpa [test] using (h True).mp (by simp [test])
  · intro h n
    simp [test,h]

end Talmud.NeighborsVatAvailability
