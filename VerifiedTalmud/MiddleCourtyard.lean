import VerifiedTalmud.Catalog

namespace Talmud.MiddleCourtyard
open Catalog

/- SOURCE: Eruvin 48b:8.
MODELING: Only direct transfers between the middle and an outer courtyard. Compare Rav’s account of Shimon with his account of the Rabbis. No permission for passage from one outer courtyard to the other. -/

def transfer (via source : Person) (shimon outward : Prop) :=
  via = «rav-yehudah-b-yechezkel» ∧ source = rav ∧ (shimon ∨ ¬ outward)

theorem distinguishing (outward : Prop) :
    (transfer «rav-yehudah-b-yechezkel» rav True outward ∧
      ¬ transfer «rav-yehudah-b-yechezkel» rav False outward) ↔ outward := by
  simp [transfer]

theorem roundTrip (s : Prop) :
    (∀ outward : Prop, transfer «rav-yehudah-b-yechezkel» rav s outward) ↔ s := by
  constructor
  · intro h
    exact (h True).2.2.resolve_right (fun f => f trivial)
  · exact fun h _ => ⟨rfl,rfl,Or.inl h⟩

end Talmud.MiddleCourtyard
