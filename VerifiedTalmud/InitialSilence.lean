import VerifiedTalmud.Catalog

namespace Talmud.InitialSilence
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:5:4.
MODELING: After a later refusal, Rabbi presumes acceptance from initial silence and Gamliel’s son infers rejection. Track initial explicit responses separately. -/

def first (p : Person) (accepted : Prop) (refused : Prop) := p=rabi ∧ (accepted ∨ (¬accepted ∧ ¬refused))

def second (p : Person) (accepted : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ accepted

theorem silentCase (accepted : Prop) (refused : Prop) : first rabi accepted refused ∧ ¬second «rabban-shimon-b-gamliel-(ii)» accepted ↔ ¬accepted ∧ ¬refused := by
  unfold first second at *
  grind

theorem expressChoices (accepted : Prop) (refused : Prop) : accepted ∨ refused → (first rabi accepted refused ↔ second «rabban-shimon-b-gamliel-(ii)» accepted) := by
  unfold first second at *
  grind

end Talmud.InitialSilence
