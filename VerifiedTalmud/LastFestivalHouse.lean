import VerifiedTalmud.Catalog

namespace Talmud.LastFestivalHouse
open Catalog

/- SOURCE: Jerusalem Talmud Sukkah 4:5:4.
MODELING: Yehoshua ben Levi’s location and Shmuel’s case of changing one’s mind after kiddush. Test simultaneous compliance without harmonizing the conflicting intention reports. -/

def location (p : Person) (house : Prop) := p=«rabbi-yehoshua-b-levi» ∧ house

def renewal (p : Person) (changed : Prop) (again : Prop) := p=«shmuel-(amora)» ∧ (changed → again)

theorem extraRequirement (house : Prop) (changed : Prop) (again : Prop) : location «rabbi-yehoshua-b-levi» house ∧ ¬renewal «shmuel-(amora)» changed again ↔ house ∧ changed ∧ ¬again := by
  unfold location renewal at *
  grind

theorem noSubstitution (house : Prop) (changed : Prop) (again : Prop) : again → (location «rabbi-yehoshua-b-levi» house ∧ renewal «shmuel-(amora)» changed again ↔ house) := by
  unfold location renewal at *
  grind

end Talmud.LastFestivalHouse
