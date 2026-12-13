import VerifiedTalmud.Catalog

namespace Talmud.PrayerPlaceContexts
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:1:11.
MODELING: In the proposed reconciliation take the home encouragement as individual and the dedicated-place requirement as communal. A home might itself be designated. -/

def homeCase (p : Person) (home : Prop) (publicCase : Prop) := p=«rabbi-yochanan-b-napacha» ∧ home ∧ ¬publicCase

def general (home : Prop) (designated : Prop) := home → designated

def qualified (designated : Prop) (publicCase : Prop) := publicCase → designated

theorem whyScopeMatters (home : Prop) (designated : Prop) (publicCase : Prop) : homeCase «rabbi-yochanan-b-napacha» home publicCase ∧ ¬general home designated ↔ home ∧ ¬publicCase ∧ ¬designated ∧ qualified designated publicCase := by
  unfold homeCase general qualified at *
  grind

theorem sameLocationDifferentResult (home : Prop) (designated : Prop) : home → (¬(qualified designated True ↔ qualified designated False) ↔ ¬designated) := by
  unfold qualified at *
  grind

end Talmud.PrayerPlaceContexts
