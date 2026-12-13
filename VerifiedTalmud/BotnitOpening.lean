import VerifiedTalmud.Catalog

namespace Talmud.BotnitOpening
open Catalog

/- SOURCE: Nedarim 23a:2–3.
MODELING: Botnit denotes the speaker called son of Abba Shaul ben Botnit. Test a change from earlier affirmative answers to the new counterfactual about troubling the sages. -/

def opening (p : Person) (earlierYes : Prop) (troubleYes : Prop) := p=«botnit» ∧ (¬earlierYes ∨ ¬troubleYes)

theorem newGround (earlierYes : Prop) (troubleYes : Prop) : opening «botnit» earlierYes troubleYes ∧ ¬(¬earlierYes) ↔ earlierYes ∧ ¬troubleYes := by
  unfold opening at *
  grind

theorem noFurtherOpening (earlierYes : Prop) (troubleYes : Prop) : troubleYes → (opening «botnit» earlierYes troubleYes ↔ ¬earlierYes) := by
  unfold opening at *
  grind

end Talmud.BotnitOpening
