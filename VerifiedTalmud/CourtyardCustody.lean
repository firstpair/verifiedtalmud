import VerifiedTalmud.Catalog

namespace Talmud.CourtyardCustody
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 5:4:1.
MODELING: Restrict to the owner’s duty in the permission clause. Model explicit acceptance of custody within authorized entry as Rabbi’s additional requirement, keeping other conditions fixed. Do not infer the rules of other claims. -/

def undertaken (p : Person) (permitted accepted : Prop) :=
  p = rabi ∧ permitted ∧ accepted

theorem split (p a : Prop) :
    (p ∧ ¬ undertaken rabi p a) ↔ p ∧ ¬ a := by
  simp [undertaken]
  <;> grind

theorem sameRecords (permit accept : Nat → Prop) :
    (∀ i, undertaken rabi (permit i) (accept i) ↔ permit i) ↔
      ∀ i, permit i → accept i := by
  simp [undertaken]
  <;> grind

theorem cannotInfer :
    ¬ ∃ f : Prop → Prop, ∀ p a : Prop, f p ↔ undertaken rabi p a := by
  rintro ⟨f,h⟩
  have x := (h True True).mpr ⟨rfl,trivial,trivial⟩
  exact ((h True False).mp x).2.2

end Talmud.CourtyardCustody
