import VerifiedTalmud.Catalog

namespace Talmud.PrayerPreparation
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:3:18.
MODELING: Test the unqualified prayer objection in Johanan’s report against the stated qualification for a bearable need in the other category. -/

def broad (p : Person) (need : Prop) := p=«rabbi-yochanan-b-napacha» ∧ need

def limited (need : Prop) (liquid : Prop) (bearable : Prop) := need ∧ (liquid ∨ ¬bearable)

theorem qualification (need : Prop) (liquid : Prop) (bearable : Prop) : broad «rabbi-yochanan-b-napacha» need ∧ ¬limited need liquid bearable ↔ need ∧ ¬liquid ∧ bearable := by
  unfold broad limited at *
  grind

theorem stableDomain (need : Prop) (liquid : Prop) (bearable : Prop) : ¬bearable → (limited need liquid bearable ↔ broad «rabbi-yochanan-b-napacha» need) := by
  unfold broad limited at *
  grind

end Talmud.PrayerPreparation
