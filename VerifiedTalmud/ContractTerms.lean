import VerifiedTalmud.Catalog

namespace Talmud.ContractTerms
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 5:2:3.
MODELING: Use Meir’s document criterion and Judah’s distinction by additional terms. These compare two stated categories only. -/

def meir (p : Person) (wife : Prop) (document : Prop) := p=«rabbi-meir» ∧ (wife ↔ document)

def judah (p : Person) (wife : Prop) (document : Prop) (conditions : Prop) := p=«rabbi-yehudah-b-ilai» ∧ document ∧ (wife ↔ conditions)

theorem commonClassification (wife : Prop) (document : Prop) (conditions : Prop) : meir «rabbi-meir» wife document ∧ judah «rabbi-yehudah-b-ilai» wife document conditions ↔ wife ∧ document ∧ conditions := by
  unfold meir judah at *
  grind

theorem bareContract (wife : Prop) (document : Prop) (conditions : Prop) : judah «rabbi-yehudah-b-ilai» wife document conditions → (¬meir «rabbi-meir» wife document ↔ document ∧ ¬conditions) := by
  unfold meir judah at *
  grind

end Talmud.ContractTerms
