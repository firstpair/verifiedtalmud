import VerifiedTalmud.ReversedArgument

namespace Talmud.OptionalCounterexample
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:2:1.
MODELING: Joshua’s festival example challenges Eliezer’s inference from a stronger permission. Compare an unrestricted version with one limited to obligatory cases, using the conditional from Jerusalem Pesachim 6:3. No ranking of other rules is assumed. -/

def exampleCase (p : Person) (required greater lesser : Prop) :=
  p=«rabbi-yehoshua-b-hananyah» ∧ ¬required ∧ greater ∧ ¬lesser

theorem refutation (r g l : Prop) (h : exampleCase «rabbi-yehoshua-b-hananyah» r g l) :
    ¬ReversedArgument.bridge Person.eliezer g l := by
  rw [ReversedArgument.failure]
  exact h.2.2

theorem limitedScope (r g l : Prop) (h : exampleCase «rabbi-yehoshua-b-hananyah» r g l) :
    r → ReversedArgument.bridge Person.eliezer g l := by
  exact fun e => False.elim (h.2.1 e)

theorem exactScope (r g l : Prop) :
    ((r → ReversedArgument.bridge Person.eliezer g l) ∧ ¬ReversedArgument.bridge Person.eliezer g l)
    ↔ exampleCase «rabbi-yehoshua-b-hananyah» r g l := by
  rw [ReversedArgument.failure]
  unfold exampleCase ReversedArgument.bridge
  grind

end Talmud.OptionalCounterexample
