import VerifiedTalmud.Catalog

namespace Talmud.HallelBreaks
open Catalog

/- SOURCE: Berakhot 14a:3–6.
MODELING: For the objection to Rabba, model interruption as occurring when the day and paragraph position permit it and the visitor is regarded as sufficiently important. This extra behavioral premise tests the explanation. It is not a duty to interrupt. -/

def interrupts (p : Person) (complete middle important : Prop) := p=«rabbah-b-nachmani» ∧ important ∧ (¬complete ∨ ¬middle)

theorem difference (m i : Prop) : interrupts «rabbah-b-nachmani» False m i ∧ ¬interrupts «rabbah-b-nachmani» True m i ↔ m ∧ i := by
  unfold interrupts at *
  grind

theorem observation (m i : Prop) : ¬interrupts «rabbah-b-nachmani» False m i ↔ ¬i := by
  unfold interrupts at *
  grind

end Talmud.HallelBreaks
