import VerifiedTalmud.Catalog

namespace Talmud.ParentalOpening
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:1:1.
MODELING: Test only use of parental honor as a ground for opening discussion of a vow. Availability of a ground does not itself dissolve a vow. The objection about divine honor is kept separate. -/

def opening (p : Person) (parents : Prop) :=
  p = Person.eliezer ∧ parents

theorem difference (p m : Prop) :
    (opening Person.eliezer p ∧ ¬ (p ∧ m)) ↔ p ∧ ¬ m := by
  simp [opening]
  <;> grind

theorem records (p m : Nat → Prop) :
    (∀ i, opening Person.eliezer (p i) ↔ (p i ∧ m i)) ↔
      ∀ i, p i → m i := by
  simp [opening]
  <;> grind

end Talmud.ParentalOpening
