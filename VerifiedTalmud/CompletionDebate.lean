import VerifiedTalmud.Catalog

namespace Talmud.CompletionDebate
open Catalog

/- SOURCE: Zevachim 52b:13–17.
MODELING: Joshua ben Levi describes the consequence of a view requiring remnants. The reply denies that this fixes which interpretation he assigned to this dispute. -/

def completionDebate (p : Person) (essential : Prop) (restart : Prop) (here : Prop) := p=«rabbi-yehoshua-b-levi» ∧ ((essential → restart) ∧ (here → essential))

theorem criterion (essential : Prop) (restart : Prop) (here : Prop) (h : completionDebate «rabbi-yehoshua-b-levi» essential restart here) (u : here) : restart := by
  unfold completionDebate at *
  grind

theorem consequence : completionDebate «rabbi-yehoshua-b-levi» True True True ∧ completionDebate «rabbi-yehoshua-b-levi» False False False := by
  unfold completionDebate at *
  grind

end Talmud.CompletionDebate
