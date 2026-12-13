import VerifiedTalmud.Catalog

namespace Talmud.ScholarPractice
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 4:5:1–2.
MODELING: Contrast reading the final words as a universal directive with the interrogative reading explicitly reported by Lakish. Record when abstention is expected by the local practice rule. No inference about voluntary abstention is needed. -/

def idle (speaker : Person) (directive scholar localRest : Prop) :=
  speaker=«rabban-shimon-b-gamliel-(ii)» ∧ (directive ∨ scholar ∨ localRest)

theorem gap (s l : Prop) : (idle «rabban-shimon-b-gamliel-(ii)» True s l ∧ ¬idle «rabban-shimon-b-gamliel-(ii)» False s l) ↔ ¬s ∧ ¬l := by
  unfold idle at *
  grind

theorem localChange (d s : Prop) : (idle «rabban-shimon-b-gamliel-(ii)» d s True ∧ ¬idle «rabban-shimon-b-gamliel-(ii)» d s False) ↔ ¬d ∧ ¬s := by
  unfold idle at *
  grind

end Talmud.ScholarPractice
