import VerifiedTalmud.Catalog

namespace Talmud.PriorLogIntent
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 4:2:7.
MODELING: Jeremiah’s permission and the explicit two-way response in the study house. Compare prior intention to a candidate test admitting same-day intention too. -/

def ready (p : Person) (yesterday : Prop) := p=«rabbi-yirmeyah» ∧ yesterday

def wider (yesterday : Prop) (today : Prop) := yesterday ∨ today

theorem lateChoice (yesterday : Prop) (today : Prop) : wider yesterday today ∧ ¬ready «rabbi-yirmeyah» yesterday ↔ today ∧ ¬yesterday := by
  unfold ready wider at *
  grind

theorem noSecondVeto (yesterday : Prop) (today : Prop) : ready «rabbi-yirmeyah» yesterday → ((yesterday ∧ today) ↔ today) := by
  unfold ready at *
  grind

end Talmud.PriorLogIntent
