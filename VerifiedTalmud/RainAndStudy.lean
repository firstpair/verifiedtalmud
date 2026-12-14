import VerifiedTalmud.Catalog

namespace Talmud.RainAndStudy
open Catalog

/- SOURCE: Taanit 24a:18.
MODELING: Take Rabba's comparison of study at face value for the argument. Earlier and later denote the reported responses to the fast. No empirical weather model. -/

def prior (p : Person) (earlier : Prop) := p=«rav-yehudah-b-yechezkel» ∧ earlier

def present (p : Person) (later : Prop) (superior : Prop) := p=«rabbah-b-nachmani» ∧ ¬later ∧ superior

def transfer (earlier : Prop) (later : Prop) (superior : Prop) := earlier → superior → later

theorem counterexample (earlier : Prop) (later : Prop) (superior : Prop) : prior «rav-yehudah-b-yechezkel» earlier → present «rabbah-b-nachmani» later superior → ¬transfer earlier later superior := by
  unfold prior present transfer at *
  grind

theorem additionalPremise (earlier : Prop) (later : Prop) (superior : Prop) : prior «rav-yehudah-b-yechezkel» earlier → present «rabbah-b-nachmani» later superior → ∀ b : Prop, (earlier → superior → b → later) ↔ ¬b := by
  unfold prior present at *
  grind

end Talmud.RainAndStudy
