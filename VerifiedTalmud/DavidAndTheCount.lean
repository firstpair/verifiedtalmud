import VerifiedTalmud.Catalog

namespace Talmud.DavidAndTheCount
open Catalog

/- SOURCE: Yoma 22b:15–16.
MODELING: For David's reported acceptance of slander compare Shmuel's denial with Rav's account plus the Gemara's answer that punishment was already exacted. Count only an accepted and unaccounted offense in this argument. -/

def denial (p : Person) (accepted : Prop) := p=«shmuel-(amora)» ∧ ¬accepted

def answer (p : Person) (accepted : Prop) (repaid : Prop) := p=rav ∧ accepted ∧ repaid

def ledger (p : Person) (accepted : Prop) (repaid : Prop) (counted : Prop) := p=«king-david» ∧ (counted ↔ accepted ∧ ¬repaid)

theorem sharedExclusion (accepted : Prop) (repaid : Prop) (counted : Prop) : ledger «king-david» accepted repaid counted → (denial «shmuel-(amora)» accepted ∨ answer rav accepted repaid) → ¬counted ∧ ¬(denial «shmuel-(amora)» accepted ∧ answer rav accepted repaid) := by
  unfold denial answer ledger at *
  grind

theorem noChoiceOfHistory (accepted : Prop) (repaid : Prop) (counted : Prop) : ledger «king-david» accepted repaid counted → (¬counted ↔ denial «shmuel-(amora)» accepted ∨ answer rav accepted repaid) := by
  unfold denial answer ledger at *
  grind

end Talmud.DavidAndTheCount
