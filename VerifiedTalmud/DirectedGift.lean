import VerifiedTalmud.Catalog

namespace Talmud.DirectedGift
open Catalog

/- SOURCE: Bava Metzia 78b:8–9.
MODELING: Contrast Meir's expressed ground of departure from intent with the objection that public suspicion could explain the case. Restrict the two garments to robe and cloak. -/

def direction (p : Person) (promisedRobe : Prop) (boughtRobe : Prop) (barred : Prop) := p=«rabbi-meir» ∧ (¬(promisedRobe ↔ boughtRobe) → barred)

def reputation (suspicion : Prop) (barred : Prop) := suspicion → barred

theorem discriminatingCounterexample (promisedRobe : Prop) (boughtRobe : Prop) (suspicion : Prop) (barred : Prop) : reputation suspicion barred ∧ ¬direction «rabbi-meir» promisedRobe boughtRobe barred ↔ ¬suspicion ∧ ¬barred ∧ ¬(promisedRobe ↔ boughtRobe) := by
  unfold direction reputation at *
  grind

theorem whenEvidenceCoincides (promisedRobe : Prop) (boughtRobe : Prop) (suspicion : Prop) (barred : Prop) : (suspicion ↔ ¬(promisedRobe ↔ boughtRobe)) → (direction «rabbi-meir» promisedRobe boughtRobe barred ↔ reputation suspicion barred) := by
  unfold direction reputation at *
  grind

end Talmud.DirectedGift
