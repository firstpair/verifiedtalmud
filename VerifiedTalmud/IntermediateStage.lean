import VerifiedTalmud.Catalog

namespace Talmud.IntermediateStage
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:11:6.
MODELING: Use the chain traced to Rav for the specified layered arrangement. Onset is when the sign appears between the layers and deadline the latest admissible moment. -/

def ready (p : Person) (onset : Nat) (deadline : Nat) := p=rav ∧ onset≤deadline

theorem delayBudget (onset : Nat) (deadline : Nat) (delay : Nat) : ready rav onset deadline → (ready rav (onset+delay) deadline ↔ delay≤deadline-onset) := by
  unfold ready at *
  grind

theorem noExtraSlack (onset : Nat) (deadline : Nat) : ready rav onset deadline → (¬ready rav (onset+1) deadline ↔ onset=deadline) := by
  unfold ready at *
  grind

end Talmud.IntermediateStage
