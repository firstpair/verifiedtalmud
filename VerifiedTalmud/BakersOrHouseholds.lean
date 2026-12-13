import VerifiedTalmud.Catalog

namespace Talmud.BakersOrHouseholds
open Catalog

/- SOURCE: Pesachim 37a:9–10.
MODELING: Contrast opposite reports of the restriction on figured cakes. Compare Yose's independent distinction between wafer-like and thicker cakes. Focus on making, not later fulfillment. -/

def first (baker : Prop) := ¬baker

def second (baker : Prop) := baker

def shape (p : Person) (thin : Prop) := p=«rabbi-yose-b-chalafta» ∧ thin

theorem whichAccountAgrees (baker : Prop) (thin : Prop) : (shape «rabbi-yose-b-chalafta» thin ↔ first baker) ↔ (baker ↔ ¬thin) := by
  unfold first shape at *
  grind

theorem noJointReconciliation (baker : Prop) (thin : Prop) : (shape «rabbi-yose-b-chalafta» thin ↔ first baker) ↔ ¬(shape «rabbi-yose-b-chalafta» thin ↔ second baker) := by
  unfold first second shape at *
  grind

end Talmud.BakersOrHouseholds
