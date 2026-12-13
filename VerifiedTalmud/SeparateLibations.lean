import VerifiedTalmud.Catalog

namespace Talmud.SeparateLibations
open Catalog

/- SOURCE: Menachot 104b:2–3.
MODELING: Model Tarfon's transfer from wine to oil and Akiva's countercriterion of being brought separately with the obligatory offering. The latter is a necessary condition in this analogy only. -/

def transfer (p : Person) (compulsory : Prop) (voluntary : Prop) := p=«rabbi-tarfon» ∧ (compulsory → voluntary)

def restriction (p : Person) (separate : Prop) (voluntary : Prop) := p=Person.akiva ∧ (voluntary → separate)

theorem oilConflict (compulsory : Prop) (separate : Prop) (voluntary : Prop) : compulsory → ¬separate → ¬(transfer «rabbi-tarfon» compulsory voluntary ∧ restriction Person.akiva separate voluntary) := by
  unfold transfer restriction at *
  grind

theorem availableEvidence (compulsory : Prop) (separate : Prop) : (transfer «rabbi-tarfon» compulsory True ∧ restriction Person.akiva separate True ∧ transfer «rabbi-tarfon» compulsory False ∧ restriction Person.akiva separate False) ↔ ¬compulsory ∧ separate := by
  unfold transfer restriction at *
  grind

end Talmud.SeparateLibations
