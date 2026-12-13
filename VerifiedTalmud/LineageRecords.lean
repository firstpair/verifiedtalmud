import VerifiedTalmud.Catalog
/-! 4:5:1. Two supplements to the list of accepted credentials. Compare the reach of each addition separately. Failure to meet one test says nothing about actual lineage or the other teacher’s final ruling. -/
namespace Talmud.LineageRecords
open Catalog

def sufficient (p : Person) (common archive army : Prop) :=
  common ∨ p = «rabbi-yose-b-chalafta» ∧ archive ∨ p = «rabbi-hanina-b-antigonos» ∧ army
theorem both (c a m : Prop) :
    sufficient «rabbi-yose-b-chalafta» c a m ∧ sufficient «rabbi-hanina-b-antigonos» c a m ↔ c ∨ a ∧ m := by
  simp only [sufficient,show «rabbi-yose-b-chalafta» ≠ «rabbi-hanina-b-antigonos» by decide,show «rabbi-hanina-b-antigonos» ≠ «rabbi-yose-b-chalafta» by decide]
  grind
theorem oneOnly (c a m : Prop) :
    sufficient «rabbi-yose-b-chalafta» c a m ∧ ¬sufficient «rabbi-hanina-b-antigonos» c a m ↔ ¬c ∧ a ∧ ¬m := by
  simp only [sufficient,show «rabbi-yose-b-chalafta» ≠ «rabbi-hanina-b-antigonos» by decide,show «rabbi-hanina-b-antigonos» ≠ «rabbi-yose-b-chalafta» by decide]
  grind
theorem independent :
    (sufficient «rabbi-yose-b-chalafta» False True False ∧ ¬sufficient «rabbi-hanina-b-antigonos» False True False) ∧
    (sufficient «rabbi-hanina-b-antigonos» False False True ∧ ¬sufficient «rabbi-yose-b-chalafta» False False True) := by
  unfold sufficient; decide

end Talmud.LineageRecords
