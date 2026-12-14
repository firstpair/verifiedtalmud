import VerifiedTalmud.Catalog

namespace Talmud.RepeatedClause
open Catalog

/- SOURCE: Sotah 3b:8–10.
MODELING: Model the objection to allocating the earlier phrase to a rule available from the later clause. Ishmael’s response allows a repeated unit for the sake of another novelty. Test need rather than the rule itself. -/

def challenge (p : Person) (later : Prop) (needed : Prop) := p=Person.akiva ∧ (later → ¬needed)

def defense (p : Person) (needed : Prop) (repetition : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (¬needed → repetition)

theorem compatibilityCost (later : Prop) (needed : Prop) (repetition : Prop) : challenge Person.akiva later needed → defense «rabbi-yishmael-b-elisha» needed repetition → later → repetition := by
  unfold challenge defense at *
  grind

theorem whenNecessityCanReturn (later : Prop) (needed : Prop) (repetition : Prop) : ¬repetition → defense «rabbi-yishmael-b-elisha» needed repetition → challenge Person.akiva later needed → needed ∧ ¬later := by
  unfold challenge defense at *
  grind

end Talmud.RepeatedClause
