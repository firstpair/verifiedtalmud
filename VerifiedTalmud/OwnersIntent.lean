import VerifiedTalmud.Catalog

namespace Talmud.OwnersIntent
open Catalog

/- SOURCE: Zevachim 47a:3.
MODELING: Compare a reading limited to the officiant with the alternative Rava explains as extending to the owner. Restrict to disqualifying intentions of the relevant kind. -/

def onlyWorker (worker : Prop) (spoiled : Prop) := spoiled ↔ worker

def inclusive (p : Person) (worker : Prop) (owner : Prop) (spoiled : Prop) := p=rava ∧ (spoiled ↔ worker ∨ owner)

theorem testOfAttribution (worker : Prop) (owner : Prop) (spoiled : Prop) : inclusive rava worker owner spoiled → (¬onlyWorker worker spoiled ↔ owner ∧ ¬worker) := by
  unfold onlyWorker inclusive at *
  grind

theorem negativeDecision (worker : Prop) (owner : Prop) (spoiled : Prop) : inclusive rava worker owner spoiled → ¬spoiled → ¬owner ∧ ¬worker ∧ onlyWorker worker spoiled := by
  unfold onlyWorker inclusive at *
  grind

end Talmud.OwnersIntent
