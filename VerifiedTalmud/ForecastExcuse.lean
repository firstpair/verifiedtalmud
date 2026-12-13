import VerifiedTalmud.Catalog

namespace Talmud.ForecastExcuse
open Catalog

/- SOURCE: Berakhot 10a:28–30.
MODELING: Hezekiah invokes a troubling forecast. Isaiah rejects reliance on that forecast to set aside the command. Compare obligation tests without asserting the predicted outcome. -/

def excuse (p : Person) (commanded : Prop) (forecast : Prop) := p=«hezekiah» ∧ commanded ∧ ¬forecast

def reply (p : Person) (commanded : Prop) := p=«isaiah» ∧ commanded

theorem divergenceCondition (commanded : Prop) (forecast : Prop) : reply «isaiah» commanded ∧ ¬excuse «hezekiah» commanded forecast ↔ commanded ∧ forecast := by
  unfold excuse reply at *
  grind

theorem changingTheForecast (commanded : Prop) (forecast : Prop) : reply «isaiah» commanded → (excuse «hezekiah» commanded forecast ↔ ¬excuse «hezekiah» commanded (¬forecast)) := by
  unfold excuse reply at *
  grind

end Talmud.ForecastExcuse
